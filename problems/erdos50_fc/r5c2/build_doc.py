"""Assemble R5C2.md from R5C2.src.md + generated tables (no typed table numbers). Usage: python3 -I build_doc.py DIR"""
import sys
d = sys.argv[1]; s = open(d + '/R5C2.src.md').read()
model = open(d + '/model_count.out').read().split('\n\n', 1)[1].split('\n', 2)[2].rstrip('\n')  # drop the 2-line header
s = s.replace('{{TABLES2}}', open(d + '/tables2.md').read().rstrip('\n')).replace('{{MODEL}}', model)
assert '{{' not in s; sys.stdout.write(s)
