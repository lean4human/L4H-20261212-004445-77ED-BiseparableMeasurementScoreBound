import Target
import Frozen

theorem wishpool_solution : wishpool_target_prop := by
  intro n d k hn hd _ Output pos bis win h _ Input ρ r K M enc
    hr ht htp hm hs hk
  classical
  let n0 : NeZero n := NeZero.of_pos (by omega)
  let d0 : NeZero d := NeZero.of_pos (by omega)
  exact @TM.frozen n d d0 h n0 ρ r K M hr ht htp hm hs k
    (fun b => Classical.propDecidable (bis (M b))) hk
