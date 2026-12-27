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
# A partial top limb may draw bits from one word beyond the mask.
for bits in [0, 64, 65, 127, 128, 129, 1089]:
    a = (1 << bits) - 1
    for k in [0, 1, 31, 32, 63, 64, 65, bits, 2**32, 2**64 - 1]:
        for mask in [0, 2**64 - 1, (1 << 256) // 3, 1 << 1100]:
            out.append(f"shr_and {a} {mask} {(a >> k) & mask} {k}")
# Keep the index through a product. Try disjoint, touching and
# overlapping copies and masks that select several bits per limb.
for gap in [577, 640, 781]:
    column = sum(1 << (j * gap) for j in range(20))
    for k in [1, 64, 129]:
        for mask in [column, 3 * column]:
            for a in [(1 << (20*gap)) - 1, (1 << (15*gap)) // 7, 1 << k]:
                for width in [gap - 1, gap, gap + 1]:
                    b = (1 << width) - 1
                    out.append(f"shr_mul {a} {mask} {((a >> k) & mask) * b} {k} {b}")
# Touching copies of b can share a limb. An overlap of even one bit,
# or a second bit in a nonzero limb, needs the ordinary product.
for width in [65, 127, 128, 129, 511, 512, 513, 1801]:
    b = (1 << width) - 1
    for start in [0, 1, 63]:
        for gap in [width-1, width, width+1]:
            a = sum(1 << (start + i*gap) for i in range(10))
            for x in [a, a | (1 << (start + 7*gap + 1))]:
                out.append(f"mul {x} {b} {x*b}")
# A carry starting in any position of a group and continuing to the end.
for i in range(16):
    a = (1 << 1024) - 1
    b = 1 << (64*i)
    out.append(f"add {a} {b} {a+b}")
    even = a // 3
    out.append(f"add {even} {2*even | b} {a+b}")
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
