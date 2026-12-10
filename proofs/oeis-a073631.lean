import OMAStatements.S_oeis_a073631

-- The square witness already appears in the upstream disproof.
abbrev p := 3842760169
abbrev k := p * p

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073631.main) := by
  intro h
  have e : 2 ^ (k-1) ≡ 3 ^ (k-1) [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    reduce_mod_char
  exact (by decide : ¬ (k = 1 ∨ k = 529))
    (h.1 k ⟨by decide, Nat.not_prime_mul (a := p) (b := p) (by decide) (by decide), e.dvd'⟩ ⟨p, rfl⟩)
