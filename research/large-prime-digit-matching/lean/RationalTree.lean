import RationalLift
import Mathlib.Tactic.Ring

namespace RationalSparse

def extend (x : Row) (d f : ℕ) : Row := (x.1*d,x.2*f)

def source (rows : List Row) (site : ℕ) : Row := rows[site/16]?.getD (0,0)

def valid (ds : List ℕ) (rows : List Row) (site : ℕ) : Bool :=
  decide (site/16 < rows.length) && ds.contains (site%16)

def options (ds : List ℕ) (rows : List Row) (site : ℕ) : List Row :=
  (ds.filter (fun f => f != site%16)).map (extend (source rows site) (site%16))

def obligations (ds : List ℕ) (rows : List Row) (sites : List ℕ) : List (List Row) :=
  rows.map (fun x => [x]) ++ sites.map (options ds rows)

def Present (p : ℕ) [Fact p.Prime] (R : Finset (ZMod p)) (rows : List Row) : Prop :=
  denominatorOK p rows ∧ ∀ x ∈ rows, val p x ∈ R

def Needs (p : ℕ) [Fact p.Prime] (ds : List ℕ) (R : Finset (ZMod p)) : Prop :=
  ∀ x ∈ R, ∀ d ∈ ds, ∃ f ∈ ds, f ≠ d ∧ x*(d : ZMod p)/(f : ZMod p) ∈ R

private theorem source_mem {ds : List ℕ} {rows : List Row} {site : ℕ} (h : valid ds rows site = true) :
    source rows site ∈ rows ∧ site%16 ∈ ds := by
  obtain ⟨hi,hd⟩ := Bool.and_eq_true_iff.mp h
  have hi' : site/16 < rows.length := of_decide_eq_true hi
  exact ⟨by simp [source,List.getElem?_eq_getElem hi'],List.contains_iff_mem.mp hd⟩

private theorem value_extend {p : ℕ} [Fact p.Prime] (x : Row) (d f : ℕ) :
    val p (extend x d f) = val p x*(d : ZMod p)/(f : ZMod p) := by
  simp only [val,extend,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem option_den {p : ℕ} [Fact p.Prime] {ds : List ℕ} {rows : List Row} {site : ℕ}
    (hd : ∀ d ∈ ds, (d : ZMod p) ≠ 0) (hs : valid ds rows site = true)
    (hrows : denominatorOK p rows) : denominatorOK p (options ds rows site) := by
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  have h := hrows _ (source_mem hs).1
  change (((source rows site).2 * f : ℕ) : ZMod p) ≠ 0
  rw [Nat.cast_mul]
  exact mul_ne_zero h (hd f (List.mem_filter.mp hf).1)

private theorem option_hit {p : ℕ} [Fact p.Prime] {ds : List ℕ} {rows : List Row} {site : ℕ}
    {R : Finset (ZMod p)} (hR : Needs p ds R) (hrows : Present p R rows)
    (hs : valid ds rows site = true) : ∃ x ∈ options ds rows site, val p x ∈ R := by
  have src := source_mem hs
  obtain ⟨f,hf,hne,hval⟩ := hR _ (hrows.2 _ src.1) _ src.2
  exact ⟨_,List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,by simpa using hne⟩,rfl⟩,
    by rwa [value_extend]⟩

def zipped {A B : Type*} (test : A → B → Bool) : List A → List B → Bool
  | [],[] => true
  | x::xs,y::ys => test x y && zipped test xs ys
  | _,_ => false

private theorem zip_find {A B : Type*} (test : A → B → Bool) (xs : List A) (ys : List B)
    (h : zipped test xs ys = true) {x : A} (hx : x ∈ xs) : ∃ y, test x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons z zs ih =>
      cases ys with
      | nil => simp [zipped] at h
      | cons y ys =>
        obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp h
        obtain rfl|hx := List.mem_cons.mp hx
        · exact ⟨y,hf⟩
        · exact ih ys hr hx

inductive Tree where
  | c (sites : List ℕ)
  | b (site : ℕ) (children : List Tree)

def check (q k : ℕ) (ds : List ℕ) : ℕ → List Row → Tree → Bool
  | 0,_,_ => false
  | _+1,rows,.c sites =>
    sites.all (valid ds rows) && decide (k < rows.length + sites.length) &&
      apart q (obligations ds rows sites)
  | n+1,rows,.b site children =>
    valid ds rows site && zipped (fun x t => check q k ds n (x::rows) t) (options ds rows site) children

theorem check_sound {p q k : ℕ} [Fact p.Prime] {ds : List ℕ} {R : Finset (ZMod p)} (hdiv : p ∣ q)
    (hd : ∀ d ∈ ds, (d : ZMod p) ≠ 0) (hR : Needs p ds R) (hcap : R.card ≤ k)
    (fuel : ℕ) (rows : List Row) (t : Tree) (present : Present p R rows)
    (hc : check q k ds fuel rows t = true) : False := by
  induction fuel generalizing rows t with
  | zero => simp [check] at hc
  | succ fuel ih =>
    cases t with
    | c sites =>
      obtain ⟨hvh,ha⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv,hl⟩ := Bool.and_eq_true_iff.mp hvh
      have hden (g) (hg : g ∈ obligations ds rows sites) : denominatorOK p g := by
        obtain hr|hg := List.mem_append.mp hg
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
          simpa [denominatorOK] using present.1 x hx
        · obtain ⟨site,hs,rfl⟩ := List.mem_map.mp hg
          exact option_den hd (List.all_eq_true.mp hv site hs) present.1
      have hhit (g) (hg : g ∈ obligations ds rows sites) : ∃ x ∈ g, val p x ∈ R := by
        obtain hr|hg := List.mem_append.mp hg
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
          exact ⟨x,by simp,present.2 x hx⟩
        · obtain ⟨site,hs,rfl⟩ := List.mem_map.mp hg
          exact option_hit hR present (List.all_eq_true.mp hv site hs)
      have bound := finite_cut hdiv _ R hden hhit ha
      simp only [obligations,List.length_append,List.length_map] at bound
      have hlt : k < rows.length + sites.length := of_decide_eq_true hl
      omega
    | b site children =>
      obtain ⟨hv,hz⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨x,hx,hRmem⟩ := option_hit hR present hv
      obtain ⟨t,ht⟩ := zip_find _ _ _ hz hx
      apply ih (x::rows) t _ ht
      constructor
      · exact List.forall_mem_cons.mpr ⟨option_den hd hv present.1 x hx,present.1⟩
      · exact List.forall_mem_cons.mpr ⟨hRmem,present.2⟩

end RationalSparse
