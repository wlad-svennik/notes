import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t1024 : Span program 1024 16 := span (by decide +kernel)
theorem t1040 : Span program 1040 16 := span (by decide +kernel)
theorem t1056 : Span program 1056 16 := span (by decide +kernel)
theorem t1072 : Span program 1072 16 := span (by decide +kernel)
theorem t1088 : Span program 1088 16 := span (by decide +kernel)
theorem t1104 : Span program 1104 16 := span (by decide +kernel)
theorem t1120 : Span program 1120 16 := span (by decide +kernel)
theorem t1136 : Span program 1136 16 := span (by decide +kernel)
end Wall
