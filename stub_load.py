"""stub_load.py <workspace> <check output>: replaces every generated function body with a
load-stage error by `rt.todo`, so the checker reaches types. Prints how many it replaced."""
import re, sys, collections
every = len(sys.argv) > 3
ws, out = sys.argv[1], open(sys.argv[2], errors='replace').read()
hits = collections.defaultdict(dict)
for m in re.finditer((r'^\[\w+\]' if every else r'^\[load\]') + r' (?:rejected|unsupported) (\w+): (.*?) at ((?:gen|src)/\S+?\.blood):(\d+):\d+(?: \(expr \d+\))?$', out, re.M):
    hits[m.group(3)].setdefault(int(m.group(4)), f'{m.group(1)}: {m.group(2)[:90]}')
def depth(l):
    # Net braces outside strings and character literals.
    l = re.sub(r"'(\\.|[^'\\])'", '', l)
    l = re.sub(r'"(\\.|[^"\\])*"', '', l)
    return l.count('{') - l.count('}')
n = 0
for f, errs in hits.items():
    p = f'{ws}/{f}'
    ls = open(p).read().split('\n')
    head = re.compile(r'^\s*(pub |priv )?fn ')
    done = set()
    for at, msg in sorted(errs.items(), reverse=True):
        i = at - 1
        while i >= 0 and not head.match(ls[i]): 
            if re.match(r'^(struct|enum|trait|const|impl)\b', ls[i]): i = -1; break
            i -= 1
        if i < 0 or i in done or not re.search(r'\{( .*\})?$', ls[i]): continue
        if ls[i].startswith('    ') and i == at - 1 and ls[i].endswith('{') : pass
        one = ls[i].rstrip().endswith('}')
        # A signature error cannot be stubbed away.
        sig = ls[i]
        cut = re.search(r' \{( |$)(?!\s*std\.sys)', re.sub(r'needs \{[^}]*\}|fails \{[^}]*\}', lambda m: '#' * len(m.group(0)), sig))
        if not cut: continue
        body = ' { rt.todo("stubbed: %s") }' % re.sub(r'[^\w .:,()-]', '', msg)
        if one: ls[i] = sig[:cut.start()] + body
        else:
            d, j = depth(ls[i]), i
            ind = len(ls[i]) - len(ls[i].lstrip())
            while j + 1 < len(ls):
                j += 1
                if ls[j].startswith(' ' * ind + '}') and not ls[j].startswith(' ' * (ind + 1)): break
            ls[i] = sig[:cut.start()] + body
            ls[i + 1:j + 1] = []
        done.add(i); n += 1
        print(f'{f}\t{sig.strip()[3:].split("(")[0]}\t{msg}', file=sys.stderr)
    open(p, 'w').write('\n'.join(ls))
print(n)
