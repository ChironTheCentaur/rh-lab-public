import MillsUncond
#print axioms MillsUncond.eventually_prime_interval_two_thirds
#print axioms MillsUncond.eventually_prime_between_cubes
#print axioms MillsUncond.mills_exists'
#print axioms MillsUncond.mills_exists_least
-- statement fidelity: formal-conjectures statements, checked by elaboration
example : ∃ A > 1, Mills.IsMills A := MillsUncond.mills_exists'
example : ∃ A, Mills.IsMinMills A := MillsUncond.mills_exists_least
