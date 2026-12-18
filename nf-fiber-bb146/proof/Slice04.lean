import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t512 : Span program 512 16 := span (by decide +kernel)
theorem t528 : Span program 528 16 := span (by decide +kernel)
theorem t544 : Span program 544 16 := span (by decide +kernel)
theorem t560 : Span program 560 16 := span (by decide +kernel)
theorem t576 : Span program 576 16 := span (by decide +kernel)
theorem t592 : Span program 592 16 := span (by decide +kernel)
theorem t608 : Span program 608 16 := span (by decide +kernel)
theorem t624 : Span program 624 16 := span (by decide +kernel)
end Wall
