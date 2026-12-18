module
public import TSP.Parity.Envelope

@[expose] public section
namespace TSP.Mix
set_option maxRecDepth 32000
set_option maxHeartbeats 160000000

theorem early_tests : lowTest 4 first && lowTest 6 first &&
    lowTest 4 middle && lowTest 6 middle := by decide +kernel

theorem late_tests : highTest penultimate && highTest endpoint := by decide +kernel
end TSP.Mix
