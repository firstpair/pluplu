import random, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
def rnd(bits):
    k = random.choice([0, 1, 2, 3, 4, 5])
    if k == 0: return random.getrandbits(bits)
    if k == 1: return (1 << bits) - random.getrandbits(max(1, bits // 3)) - 1 if bits else 0
    if k == 2: return (random.getrandbits(max(1, bits // 2)) << (bits // 2))
    if k == 4: return 1 << bits   # hardly any limbs that are not 0, and a column of a table of bits
    if k == 5: return sum(random.getrandbits(1) << i for i in range(random.randrange(100), bits, random.choice([130, 781, 1999])))
    v = 0
    for _ in range(max(1, bits // 64)):
        v = (v << 64) | random.choice([0, 1, 2**64 - 1, 2**63, random.getrandbits(64)])
    return v
import math
out = []
sizes = [0, 1, 7, 63, 64, 65, 127, 128, 129, 200, 640, 1900, 2048, 4097, 9000, 20000, 70000]
for _ in range(2500):
    a = max(0, rnd(random.choice(sizes))); b = max(0, rnd(random.choice(sizes)))
    op = random.choice(["add", "sub", "mul", "div", "mod", "gcd", "and", "or", "xor"])
    r = {"add": a + b, "sub": max(0, a - b), "mul": a * b, "div": a // b if b else 0, "mod": a % b if b else a,
         "gcd": math.gcd(a, b), "and": a & b, "or": a | b, "xor": a ^ b}[op]
    out.append(f"{op} {a} {b} {r}")
for _ in range(300):
    a = max(0, rnd(random.choice(sizes[:12]))); e = random.randrange(0, 40)
    out.append(f"pow {a} {e} {a ** e}")
    k = random.randrange(0, 5000)
    out.append(f"shl {a} {k} {a << k}")
    out.append(f"shr {a} {k} {a >> k}")
for bits in [300000, 1000000]:
    a = random.getrandbits(bits); b = random.getrandbits(bits // 2) | 1
    out.append(f"mul {a} {b} {a * b}"); out.append(f"div {a} {b} {a // b}"); out.append(f"mod {a} {b} {a % b}")
    out.append(f"add {a} {b} {a + b}")
print("\n".join(out))
