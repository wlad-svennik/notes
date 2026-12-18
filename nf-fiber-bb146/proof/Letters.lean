import Cursor
namespace CountUp
inductive Letter where | a | b | c | z | s | i | f
def row0 : List Letter := [.a,.b,.s,.f,.b,.s,.b,.a,.s,.c,.a,.s,.s,.s]
def row1 : List Letter := [.z]
def row2 : List Letter := [.c,.c,.s,.i,.i,.b,.s,.i,.c,.s,.i]
def row3 : List Letter := [.b,.c,.s,.i,.b,.a,.s,.i,.a,.c,.s,.i,.s,.s]
def row4 : List Letter := [.z,.i,.a,.s,.i,.b,.s,.i,.c,.s,.i,.a,.c,.c,.s,.i,.i,.s,.i,.b,.c,.s,.i,.s,.i,.s,.i]
def row5 : List Letter := [.a,.c,.s,.i,.b,.a,.s,.i,.b,.c,.s,.i,.s,.i,.s]
def row6 : List Letter := [.b,.a,.s,.i,.a,.c,.s,.i,.b,.c,.s,.i,.s,.i,.s]
def row7 : List Letter := [.z,.c,.c,.s,.i,.i,.s,.i,.b,.s,.i,.c,.s,.i,.z,.c,.c,.s,.i,.i,.s,.i,.c,.s,.i,.c,.s,.i,.s,.b,.c,.s,.i,.s]
def row8 : List Letter := [.c,.b,.c,.s,.i,.i,.s,.i,.b,.b,.c,.s,.i,.i,.s,.i,.s,.i,.b,.c,.s,.i,.s]
def source := row0 ++ row1 ++ row2 ++ row3 ++ row4 ++ row5 ++ row6 ++ row7 ++ row8
end CountUp
