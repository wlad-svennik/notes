import BlankCS
import Published

theorem literal_program : Published.Halts Published.machine ↔ Gate42.Generated 2 :=
  Published.literal.trans BlankCS.literal

#print axioms Published.file_matches
#print axioms literal_program
