import Numerical

/- An explicit copy of the table in state order. Each line gives the two
   instructions for one state, with the zero entry first.
   SHA-256 424aea7979e6a7f486dce6462011095a13db30d083f1963823646a4a9f52e822 -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace AxCount138
open NFCS.Binary

def literal : Table := ⟨#[
    ⟨true, .right, 38⟩, ⟨false, .left, 22⟩,  -- 0
    ⟨true, .right, 1⟩, ⟨true, .left, 46⟩,  -- 1
    ⟨true, .right, 4⟩, ⟨false, .left, 47⟩,  -- 2
    ⟨false, .right, 26⟩, ⟨true, .left, 4⟩,  -- 3
    ⟨false, .right, 6⟩, ⟨false, .right, 5⟩,  -- 4
    ⟨false, .right, 32⟩, ⟨true, .left, 5⟩,  -- 5
    ⟨false, .right, 3⟩, ⟨true, .right, 6⟩,  -- 6
    ⟨false, .left, 47⟩, ⟨true, .left, 7⟩,  -- 7
    ⟨false, .left, 7⟩, ⟨true, .left, 8⟩,  -- 8
    ⟨false, .left, 8⟩, ⟨true, .left, 9⟩,  -- 9
    ⟨false, .left, 9⟩, ⟨true, .left, 10⟩,  -- 10
    ⟨false, .left, 10⟩, ⟨true, .left, 11⟩,  -- 11
    ⟨false, .left, 11⟩, ⟨true, .left, 12⟩,  -- 12
    ⟨false, .left, 12⟩, ⟨true, .left, 13⟩,  -- 13
    ⟨false, .left, 13⟩, ⟨true, .left, 14⟩,  -- 14
    ⟨false, .left, 14⟩, ⟨true, .left, 15⟩,  -- 15
    ⟨false, .left, 3⟩, ⟨true, .left, 16⟩,  -- 16
    ⟨false, .left, 16⟩, ⟨true, .left, 17⟩,  -- 17
    ⟨false, .left, 17⟩, ⟨true, .left, 18⟩,  -- 18
    ⟨false, .left, 18⟩, ⟨true, .left, 19⟩,  -- 19
    ⟨false, .left, 19⟩, ⟨true, .left, 20⟩,  -- 20
    ⟨false, .left, 20⟩, ⟨true, .left, 21⟩,  -- 21
    ⟨false, .left, 21⟩, ⟨true, .left, 22⟩,  -- 22
    ⟨false, .left, 22⟩, ⟨true, .left, 23⟩,  -- 23
    ⟨false, .left, 23⟩, ⟨true, .left, 24⟩,  -- 24
    ⟨false, .right, 28⟩, ⟨true, .right, 25⟩,  -- 25
    ⟨true, .right, 27⟩, ⟨true, .right, 26⟩,  -- 26
    ⟨true, .right, 27⟩, ⟨false, .left, 25⟩,  -- 27
    ⟨false, .left, 29⟩, ⟨true, .right, 25⟩,  -- 28
    ⟨false, .right, 30⟩, ⟨true, .left, 31⟩,  -- 29
    ⟨false, .right, 29⟩, ⟨true, .right, 29⟩,  -- 30
    ⟨false, .left, 45⟩, ⟨true, .left, 28⟩,  -- 31
    ⟨true, .right, 31⟩, ⟨true, .left, 2⟩,  -- 32
    ⟨true, .right, 13⟩, ⟨false, .right, 24⟩,  -- 33
    ⟨true, .left, 14⟩, ⟨false, .left, 17⟩,  -- 34
    ⟨true, .left, 13⟩, ⟨false, .left, 17⟩,  -- 35
    ⟨false, .right, 115⟩, ⟨true, .left, 125⟩,  -- 36
    ⟨false, .left, 35⟩, ⟨true, .left, 0⟩,  -- 37
    ⟨true, .right, 8⟩, ⟨true, .right, 38⟩,  -- 38
    ⟨true, .right, 35⟩, ⟨true, .left, 37⟩,  -- 39
    ⟨false, .left, 120⟩, ⟨true, .left, 119⟩,  -- 40
    ⟨false, .left, 34⟩, ⟨true, .left, 36⟩,  -- 41
    ⟨false, .left, 33⟩, ⟨true, .left, 51⟩,  -- 42
    ⟨true, .left, 22⟩, ⟨false, .left, 44⟩,  -- 43
    ⟨false, .left, 138⟩, ⟨true, .left, 39⟩,  -- 44
    ⟨false, .right, 25⟩, ⟨true, .left, 65⟩,  -- 45
    ⟨false, .left, 43⟩, ⟨false, .left, 21⟩,  -- 46
    ⟨true, .left, 2⟩, ⟨true, .left, 47⟩,  -- 47
    ⟨false, .left, 61⟩, ⟨true, .left, 1⟩,  -- 48
    ⟨true, .left, 9⟩, ⟨false, .left, 20⟩,  -- 49
    ⟨true, .right, 49⟩, ⟨false, .left, 13⟩,  -- 50
    ⟨false, .left, 50⟩, ⟨false, .right, 75⟩,  -- 51
    ⟨false, .right, 12⟩, ⟨true, .left, 66⟩,  -- 52
    ⟨false, .left, 54⟩, ⟨false, .left, 9⟩,  -- 53
    ⟨true, .left, 22⟩, ⟨true, .left, 57⟩,  -- 54
    ⟨false, .left, 18⟩, ⟨true, .left, 92⟩,  -- 55
    ⟨false, .right, 37⟩, ⟨false, .left, 18⟩,  -- 56
    ⟨false, .left, 56⟩, ⟨true, .left, 0⟩,  -- 57
    ⟨false, .left, 34⟩, ⟨true, .left, 53⟩,  -- 58
    ⟨true, .left, 15⟩, ⟨false, .left, 17⟩,  -- 59
    ⟨false, .left, 58⟩, ⟨true, .left, 33⟩,  -- 60
    ⟨false, .left, 42⟩, ⟨true, .right, 98⟩,  -- 61
    ⟨false, .left, 68⟩, ⟨true, .left, 41⟩,  -- 62
    ⟨false, .left, 118⟩, ⟨true, .left, 71⟩,  -- 63
    ⟨false, .left, 51⟩, ⟨true, .left, 60⟩,  -- 64
    ⟨false, .left, 65⟩, ⟨true, .left, 127⟩,  -- 65
    ⟨true, .right, 75⟩, ⟨false, .left, 9⟩,  -- 66
    ⟨false, .left, 66⟩, ⟨false, .left, 17⟩,  -- 67
    ⟨false, .left, 67⟩, ⟨true, .right, 60⟩,  -- 68
    ⟨false, .left, 92⟩, ⟨true, .left, 64⟩,  -- 69
    ⟨false, .left, 91⟩, ⟨true, .right, 78⟩,  -- 70
    ⟨false, .left, 52⟩, ⟨true, .left, 70⟩,  -- 71
    ⟨false, .left, 62⟩, ⟨true, .left, 69⟩,  -- 72
    ⟨false, .left, 69⟩, ⟨true, .left, 72⟩,  -- 73
    ⟨false, .left, 73⟩, ⟨true, .left, 71⟩,  -- 74
    ⟨false, .right, 93⟩, ⟨true, .left, 22⟩,  -- 75
    ⟨false, .left, 40⟩, ⟨false, .left, 19⟩,  -- 76
    ⟨false, .left, 52⟩, ⟨true, .right, 89⟩,  -- 77
    ⟨false, .left, 72⟩, ⟨true, .right, 132⟩,  -- 78
    ⟨false, .left, 78⟩, ⟨true, .left, 74⟩,  -- 79
    ⟨false, .right, 100⟩, ⟨true, .left, 62⟩,  -- 80
    ⟨false, .left, 88⟩, ⟨true, .left, 74⟩,  -- 81
    ⟨false, .left, 81⟩, ⟨true, .right, 100⟩,  -- 82
    ⟨false, .left, 77⟩, ⟨true, .left, 82⟩,  -- 83
    ⟨false, .left, 83⟩, ⟨true, .left, 60⟩,  -- 84
    ⟨false, .left, 82⟩, ⟨true, .left, 84⟩,  -- 85
    ⟨false, .left, 85⟩, ⟨true, .left, 80⟩,  -- 86
    ⟨false, .left, 86⟩, ⟨true, .left, 79⟩,  -- 87
    ⟨false, .right, 102⟩, ⟨true, .left, 62⟩,  -- 88
    ⟨false, .left, 101⟩, ⟨true, .left, 61⟩,  -- 89
    ⟨false, .left, 73⟩, ⟨true, .left, 89⟩,  -- 90
    ⟨false, .left, 62⟩, ⟨true, .left, 61⟩,  -- 91
    ⟨true, .right, 52⟩, ⟨false, .left, 22⟩,  -- 92
    ⟨false, .left, 49⟩, ⟨true, .right, 22⟩,  -- 93
    ⟨false, .left, 100⟩, ⟨true, .left, 90⟩,  -- 94
    ⟨false, .right, 109⟩, ⟨true, .left, 94⟩,  -- 95
    ⟨false, .left, 103⟩, ⟨true, .left, 71⟩,  -- 96
    ⟨false, .left, 96⟩, ⟨true, .right, 85⟩,  -- 97
    ⟨false, .left, 62⟩, ⟨true, .left, 97⟩,  -- 98
    ⟨false, .left, 98⟩, ⟨true, .left, 95⟩,  -- 99
    ⟨false, .left, 70⟩, ⟨true, .left, 91⟩,  -- 100
    ⟨false, .left, 103⟩, ⟨true, .right, 87⟩,  -- 101
    ⟨false, .left, 77⟩, ⟨true, .left, 101⟩,  -- 102
    ⟨false, .right, 74⟩, ⟨true, .right, 110⟩,  -- 103
    ⟨false, .left, 73⟩, ⟨true, .left, 103⟩,  -- 104
    ⟨false, .left, 80⟩, ⟨true, .left, 104⟩,  -- 105
    ⟨false, .left, 97⟩, ⟨true, .left, 105⟩,  -- 106
    ⟨false, .left, 95⟩, ⟨true, .left, 106⟩,  -- 107
    ⟨false, .left, 88⟩, ⟨true, .left, 107⟩,  -- 108
    ⟨false, .left, 108⟩, ⟨true, .left, 102⟩,  -- 109
    ⟨false, .left, 80⟩, ⟨true, .left, 78⟩,  -- 110
    ⟨false, .left, 110⟩, ⟨true, .left, 77⟩,  -- 111
    ⟨false, .left, 126⟩, ⟨true, .left, 113⟩,  -- 112
    ⟨true, .left, 126⟩, ⟨false, .left, 55⟩,  -- 113
    ⟨false, .left, 39⟩, ⟨false, .left, 24⟩,  -- 114
    ⟨false, .left, 59⟩, ⟨true, .left, 114⟩,  -- 115
    ⟨false, .left, 92⟩, ⟨true, .left, 115⟩,  -- 116
    ⟨false, .left, 137⟩, ⟨false, .left, 12⟩,  -- 117
    ⟨true, .left, 19⟩, ⟨true, .left, 117⟩,  -- 118
    ⟨false, .left, 63⟩, ⟨false, .left, 19⟩,  -- 119
    ⟨false, .left, 112⟩, ⟨true, .right, 74⟩,  -- 120
    ⟨false, .left, 36⟩, ⟨true, .left, 55⟩,  -- 121
    ⟨false, .left, 58⟩, ⟨true, .left, 121⟩,  -- 122
    ⟨false, .left, 122⟩, ⟨false, .left, 123⟩,  -- 123
    ⟨false, .left, 116⟩, ⟨true, .left, 123⟩,  -- 124
    ⟨true, .right, 46⟩, ⟨true, .right, 68⟩,  -- 125
    ⟨true, .right, 1⟩, ⟨true, .left, 49⟩,  -- 126
    ⟨true, .left, 120⟩, ⟨true, .left, 128⟩,  -- 127
    ⟨false, .left, 129⟩, ⟨true, .left, 124⟩,  -- 128
    ⟨false, .left, 130⟩, ⟨true, .left, 116⟩,  -- 129
    ⟨false, .left, 48⟩, ⟨true, .left, 76⟩,  -- 130
    ⟨false, .left, 62⟩, ⟨true, .left, 78⟩,  -- 131
    ⟨false, .left, 131⟩, ⟨true, .left, 111⟩,  -- 132
    ⟨false, .left, 132⟩, ⟨true, .left, 109⟩,  -- 133
    ⟨false, .left, 133⟩, ⟨true, .left, 100⟩,  -- 134
    ⟨false, .left, 134⟩, ⟨true, .left, 99⟩,  -- 135
    ⟨false, .left, 135⟩, ⟨true, .left, 88⟩,  -- 136
    ⟨false, .left, 136⟩, ⟨true, .left, 87⟩  -- 137
  ]⟩

theorem identical : literal = compact := rfl

theorem numerical :
    literal.states = 138 ∧ validRows literal = true ∧ haltEdges literal = 1 ∧
    (∀ q, q ≤ literal.states → Accessible literal q) ∧
    (Halts literal ⟨0,0,0⟩ ↔ Gate42.Generated 2) := by
  rw [identical]
  exact CountingMachine.table_checked

#print axioms identical
#print axioms numerical
end AxCount138
