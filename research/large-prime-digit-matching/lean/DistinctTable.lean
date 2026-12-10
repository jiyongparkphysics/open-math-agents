import DistinctPermanent

namespace DigitPermanent
open Finset

def entries {n : ℕ} (d : Fin n → ℕ) : Finset ℕ := univ.image d

theorem tail_inj {n : ℕ} {d : Fin (n+1) → ℕ} (hd : Function.Injective d) (r : Fin (n+1)) :
    Function.Injective (tail d r) :=
  hd.comp ((Equiv.swap 0 r).injective.comp (Fin.succ_injective n))

theorem tail_entries {n : ℕ} {d : Fin (n+1) → ℕ} (hd : Function.Injective d) (r : Fin (n+1)) :
    entries (tail d r) = (entries d).erase (d r) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
    intro e
    have z := hd e
    change Equiv.swap 0 r j.succ = r at z
    rw [← Equiv.swap_apply_left 0 r] at z
    exact Fin.succ_ne_zero j ((Equiv.swap 0 r).injective z)
  · intro hx
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp mem
    let j := Equiv.swap 0 r i
    have nz : j ≠ 0 := by
      intro hz
      apply ne
      apply congrArg d
      calc
        i = Equiv.swap 0 r j := (Equiv.swap_apply_self _ _ _).symm
        _ = r := by rw [hz,Equiv.swap_apply_left]
    obtain ⟨k,hk⟩ := Fin.exists_succ_eq.mpr nz
    refine mem_image.mpr ⟨k,mem_univ _,?_⟩
    change d (Equiv.swap 0 r k.succ) = d i
    rw [hk]
    exact congrArg d (Equiv.swap_apply_self _ _ _)

def step (h : ℕ) (T : Finset ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, (∏ y ∈ S.erase x, y^h) * T (S.erase x)

/-- Any table satisfying the finite deletion equations evaluates the integer permanent. -/
theorem table_sound {h : ℕ} (T : Finset ℕ → ℕ) (empty : T ∅ = 1)
    (rec : ∀ S ⊆ Icc 1 10, S.Nonempty → S.card ≤ 8 → T S = step h T S) :
    ∀ {n : ℕ} (d : Fin n → ℕ), Function.Injective d → entries d ⊆ Icc 1 10 →
      n ≤ 8 → value d h = T (entries d) := by
  classical
  intro n
  induction n with
  | zero => intro d _ _ _; simpa [entries,value] using empty.symm
  | succ n ih =>
    intro d hd hsub hbound
    have card : (entries d).card = n+1 := by simp [entries,card_image_of_injective _ hd]
    have nonempty : (entries d).Nonempty := ⟨d 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    rw [value_succ,rec _ hsub nonempty (by simpa only [card] using hbound)]
    unfold step entries
    rw [Finset.sum_image (fun _ _ _ _ e => hd e)]
    apply sum_congr rfl
    intro r _
    have ht := tail_inj hd r
    have erase := tail_entries hd r
    have sub : entries (tail d r) ⊆ Icc 1 10 := erase ▸ (erase_subset _ _).trans hsub
    have prod : (∏ j, tail d r j ^ h) = ∏ y ∈ (entries d).erase (d r), y^h := by
      rw [← erase]
      unfold entries
      rw [prod_image (fun _ _ _ _ e => ht e)]
    rw [ih _ ht sub (by omega),prod,erase]
    rfl

end DigitPermanent
