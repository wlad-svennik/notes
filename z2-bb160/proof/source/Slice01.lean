import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t128 : Span program 128 16 := span (by decide +kernel)
theorem t144 : Span program 144 16 := span (by decide +kernel)
theorem t160 : Span program 160 16 := span (by decide +kernel)
theorem t176 : Span program 176 16 := span (by decide +kernel)
theorem t192 : Span program 192 16 := span (by decide +kernel)
theorem t208 : Span program 208 16 := span (by decide +kernel)
theorem t224 : Span program 224 16 := span (by decide +kernel)
theorem t240 : Span program 240 16 := span (by decide +kernel)
end Wall
