import GammaFree

/-!
The declarations below display the exact statements and trusted dependencies
of selected results. Replay.lean also checks the full set of logical declarations.
-/

open GammaParity GammaFree.Reverse GammaFree.Concrete GammaFree.Compression

#check GammaParity.valid_iff
#check GammaParity.mem_matrices
#check GammaParity.matrices_unique
#check GammaParity.count_step
#check GammaParity.parity
#check GammaParity.diagonal
#check gamma_free_iff
#check reverse_iff
#check expand_iff
#check expand_nodup
#check loops
#check count_bounded
#check q_support
#check q_profile
#check rep_eq_iff
#check marked_rename
#check x_step
#check q_reverse
#check weights_nd
#check weights_sum
#check coefficients
#check count_by_growth

#print axioms GammaParity.valid_iff
#print axioms GammaParity.mem_matrices
#print axioms GammaParity.matrices_unique
#print axioms GammaParity.count_step
#print axioms GammaParity.parity
#print axioms GammaParity.diagonal
#print axioms gamma_free_iff
#print axioms reverse_iff
#print axioms expand_iff
#print axioms expand_nodup
#print axioms loops
#print axioms count_bounded
#print axioms q_support
#print axioms q_profile
#print axioms rep_eq_iff
#print axioms marked_rename
#print axioms x_step
#print axioms q_reverse
#print axioms weights_nd
#print axioms weights_sum
#print axioms coefficients
#print axioms count_by_growth
