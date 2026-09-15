import sys, re
# Sum MAT_ lines elementwise across any number of output files.
acc = {}
order = []
for fn in sys.argv[1:]:
    with open(fn) as f:
        for line in f:
            m = re.match(r'(MAT_-?\d+_-?\d+):\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)', line)
            if m:
                key = m.group(1)
                vals = list(map(int, m.groups()[1:]))
                if key not in acc:
                    acc[key] = [0,0,0,0]; order.append(key)
                acc[key] = [a+b for a,b in zip(acc[key], vals)]
for key in order:
    print(f"{key}: " + " ".join(map(str, acc[key])))
