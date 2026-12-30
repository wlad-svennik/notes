import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t0 : Span program 0 16 := span (by decide +kernel)
theorem t16 : Span program 16 16 := span (by decide +kernel)
theorem t32 : Span program 32 16 := span (by decide +kernel)
theorem t48 : Span program 48 16 := span (by decide +kernel)
theorem t64 : Span program 64 16 := span (by decide +kernel)
theorem t80 : Span program 80 16 := span (by decide +kernel)
theorem t96 : Span program 96 16 := span (by decide +kernel)
theorem t112 : Span program 112 16 := span (by decide +kernel)
end Wall
