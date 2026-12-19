import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 90000000
theorem t2048 : Span program 2048 16 := span (by decide +kernel)
theorem t2064 : Span program 2064 16 := span (by decide +kernel)
theorem t2080 : Span program 2080 16 := span (by decide +kernel)
theorem t2096 : Span program 2096 16 := span (by decide +kernel)
theorem t2112 : Span program 2112 16 := span (by decide +kernel)
theorem t2128 : Span program 2128 16 := span (by decide +kernel)
theorem t2144 : Span program 2144 16 := span (by decide +kernel)
theorem t2160 : Span program 2160 16 := span (by decide +kernel)
end Wall
