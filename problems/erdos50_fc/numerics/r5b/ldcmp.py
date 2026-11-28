"""Compare two vlaw.bin files ignoring long-double padding (only the 10 value bytes of each 16-byte long double).
Production vlaw.bin was written before the padding of its 4-value header was zeroed. Usage: python3 -I ldcmp.py A B"""
import sys
a, b = open(sys.argv[1], 'rb').read(), open(sys.argv[2], 'rb').read()
H = 5 * 8
assert len(a) == len(b) and (len(a) - H) % 16 == 0, 'size mismatch'
assert a[:H] == b[:H], 'header mismatch'
bad = sum(a[i:i + 10] != b[i:i + 10] for i in range(H, len(a), 16))
print(f'long doubles compared={(len(a) - H) // 16} value mismatches={bad}')
print('VLAW VALUES MATCH' if bad == 0 else 'VLAW VALUES DIFFER'); sys.exit(1 if bad else 0)
