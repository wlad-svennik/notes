"""Emit the controller windows for the optional single-merge scan."""
from pathlib import Path
from check import read_table, compile_rows, masks, closure

def digits(bits):
    return sum(b << i for i, b in enumerate(bits))

def record(q, j, cells):
    return q, j, digits(cells)

def emit(start, stop):
    print(*start, *stop)

table, size, _ = read_table(Path("../source/machine.tm").read_bytes())
program = compile_rows(Path("../source/word.txt").read_text().splitlines())
closure(table, size, program, masks(program), observe=(record, emit))
