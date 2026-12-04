#!/usr/bin/env python3
"""Check that in every function of an emitted LLVM module the allocas of the
entry block precede the block's other instructions (CodegenLLVM/Hoist.v).

Usage: check_entry_allocas.py FILE.ll...
Prints one line per violation (function, line of the alloca, line of the
first non-alloca instruction before it) and exits with status 1 if there is
one.  Allocas in other blocks are counted and reported, not rejected."""
import re
import sys

LABEL = re.compile(r'^[A-Za-z0-9_.$-]+:')
ALLOCA = re.compile(r'^\s*%\S+\s*=\s*alloca\b')


def check(path):
    bad, other, fn = 0, 0, None
    block = first = None
    for no, line in enumerate(open(path), 1):
        line = line.rstrip('\n')
        if line.startswith('define '):
            fn = re.search(r'@([^\s(]+)', line).group(1)
            block, first = 0, None
        elif fn is None:
            continue
        elif line.startswith('}'):
            fn = None
        elif LABEL.match(line):
            block += 1
        elif line.strip() == '' or line.lstrip().startswith(';'):
            continue
        elif ALLOCA.match(line):
            if block > 1:
                other += 1
            elif first is not None:
                print(f'{path}:{no}: {fn}: alloca after the instruction at line {first}')
                bad += 1
        elif block <= 1 and first is None:
            first = no
    return bad, other


def main():
    bad = 0
    for p in sys.argv[1:]:
        b, o = check(p)
        bad += b
        print(f'{p}: {b} entry-block alloca(s) after a non-alloca instruction; '
              f'{o} alloca(s) in other blocks')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
