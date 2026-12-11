/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.Algebra.MvPolynomial.Funext

/-! Exact fibre-dimension strata of a bounded constructible family. A
coordinate projection has dense image precisely when one of its charts
contains an open subset of the whole coordinate space. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Parameters with at least one geometric point in their fibre. -/
theorem nonemptyFibre_complexity (n m b : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k (n+m))), complexity S b →
      complexity {z : Vec k n | ∃ y : Vec k m, Fin.append z y ∈ S} c := by
  obtain ⟨c,proj⟩ := constructibleCoordinateImage_bound (n+m) n b (Fin.castAdd m)
  refine ⟨c, fun k _ _ S hs ↦ ?_⟩
  convert proj k S hs using 1
  ext z
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨Fin.append z x,hx,funext (Fin.append_left z x)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ Fin.natAdd n, by simpa only [Function.comp_def,Fin.append_castAdd_natAdd] using hx⟩

private def denseCoordinates {m : ℕ} (S : Set (Vec k m)) : Prop :=
  ∀ P : Poly k m, (∀ x ∈ S, eval x P = 0) → P = 0

private theorem denseCoordinates_union {n t : ℕ} (S : Fin t → Set (Vec k n)) :
    denseCoordinates (⋃ i, S i) ↔ ∃ i, denseCoordinates (S i) := by
  classical
  constructor
  · intro h
    by_contra! none
    have failure (i) : ∃ P : Poly k n, (∀ x ∈ S i, eval x P = 0) ∧ P ≠ 0 := by
      simpa [denseCoordinates, not_forall] using none i
    choose P van nz using failure
    apply (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nz i) : ∏ i, P i ≠ 0)
    apply h
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (van i x hi)
  · rintro ⟨i,hi⟩ P van
    exact hi P (fun x hx ↦ van x (Set.mem_iUnion_of_mem i hx))

private theorem chartFibre_dense_iff [Infinite k] {n m : ℕ} (U : Chart k (n+m)) (z : Vec k n) :
    denseCoordinates {x | Fin.append z x ∈ U.carrier} ↔
      (∃ x : Vec k m, Fin.append z x ∈ U.carrier) ∧
      ∀ (x : Vec k m) (f : Poly k (n+m)), f ∈ U.equations → eval (Fin.append z x) f = 0 := by
  let g : Fin (n+m) → Poly k m := Fin.append (C ∘ z) X
  have ev (x : Vec k m) (P : Poly k (n+m)) : eval x (aeval g P) = eval (Fin.append z x) P := by
    change aeval (R := k) x (aeval g P) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    congr 2
    funext i
    cases i using Fin.addCases <;> simp [g]
  have unit (x : Vec k m) : eval x (aeval g U.inequations.prod) ≠ 0 ↔
      ∀ f ∈ U.inequations, eval (Fin.append z x) f ≠ 0 := by
    rw [ev, map_list_prod, ne_eq, List.prod_eq_zero_iff]
    simp
  constructor
  · intro dense
    constructor
    · by_contra! noPoint
      exact one_ne_zero (dense 1 (fun x hx ↦ (noPoint x hx).elim))
    · intro x f hf
      have zero := dense (aeval g f) (fun y hy ↦ (ev y f).trans (hy.1 f hf))
      rw [← ev,zero,map_zero]
  · rintro ⟨⟨x₀,hx₀⟩,allEq⟩ P van
    let G := aeval g U.inequations.prod
    have hn : G ≠ 0 := by
      intro hz
      exact ((unit x₀).mpr hx₀.2) (by change eval x₀ G = 0; rw [hz,map_zero])
    apply (fun hz : P*G = 0 ↦ (mul_eq_zero.mp hz).resolve_right hn)
    apply MvPolynomial.funext
    intro x
    rw [map_zero,map_mul]
    by_cases hx : eval x G = 0
    · rw [hx,mul_zero]
    · rw [van x ⟨allEq x,(unit x).mp hx⟩,zero_mul]

private theorem chartDenseFibre_complexity (n m b : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Chart k (n+m)), U.bounded b →
      complexity {z : Vec k n | denseCoordinates {x | Fin.append z x ∈ U.carrier}} d := by
  let c := (n+m)+b+1
  obtain ⟨p,nonempty⟩ := nonemptyFibre_complexity n m c
  obtain ⟨d,negate⟩ := constructibleComplement_bound (n+m) c
  obtain ⟨e,bad⟩ := nonemptyFibre_complexity n m d
  obtain ⟨q,good⟩ := constructibleComplement_bound n e
  refine ⟨p+q+p*q, fun k _ _ U hu ↦ ?_⟩
  let V : Chart k (n+m) := ⟨U.equations,[]⟩
  have hV : V.bounded b := ⟨by simpa [V] using (Nat.le_add_right ..).trans hu.1, fun f hf ↦
    hu.2 _ (List.mem_append_left _ (by simpa [V] using hf))⟩
  have member := nonempty k _ (Chart.complexity_carrier hu)
  have whole := good k _ (bad k _ (negate k _ (Chart.complexity_carrier hV)))
  convert member.inter whole using 1
  ext z
  change denseCoordinates {x | Fin.append z x ∈ U.carrier} ↔ _
  rw [chartFibre_dense_iff]
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not,
    V, Chart.carrier, List.not_mem_nil, false_implies, implies_true, and_true]

private theorem denseFibre_complexity (n m b : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k (n+m))), complexity S b →
      complexity {z : Vec k n | denseCoordinates {x | Fin.append z x ∈ S}} d := by
  obtain ⟨c,chart⟩ := chartDenseFibre_complexity n m b
  refine ⟨n+b*c, ?_⟩
  intro k _ _ S hS
  obtain ⟨_, parts, len, bounds, eq⟩ := hS
  let D (i : Fin parts.length) := {z : Vec k n | denseCoordinates {x | Fin.append z x ∈ (parts.get i).carrier}}
  have fibre (z : Vec k n) : {x | Fin.append z x ∈ S} =
      ⋃ i : Fin parts.length, {x | Fin.append z x ∈ (parts.get i).carrier} := by
    ext x
    simp only [eq, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨U,hu,hx⟩ ↦ (List.mem_iff_get.mp hu).elim (fun i hi ↦ ⟨i,hi ▸ hx⟩),
      fun ⟨i,hx⟩ ↦ ⟨_,parts.get_mem i,hx⟩⟩
  have eqD : {z : Vec k n | denseCoordinates {x | Fin.append z x ∈ S}} = ⋃ i, D i := by
    ext z
    simp only [D,Set.mem_ofPred_eq,Set.mem_iUnion,fibre,denseCoordinates_union]
  rw [eqD]
  exact (complexity_iUnion_fin D (fun i ↦ chart k _ (bounds _ (parts.get_mem i)))).enlarge
    (Nat.add_le_add_left (Nat.mul_le_mul_right c len) _)

/-- For any number of fibre coordinates and any threshold, the exact locus
of geometric fibres of dimension greater than that threshold has bounded
complexity. The bound is chosen before the field and the coefficients. -/
theorem largeFibreLocus_complexity (n m b s : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k (n+m))), complexity S b →
      complexity (largeFibreLocus S s) d := by
  classical
  let A := Fin (s+1) → Fin m
  let cols (a : A) : Fin (n+(s+1)) → Fin (n+m) := Fin.append (Fin.castAdd m) (Fin.natAdd n ∘ a)
  choose c image using fun a : A ↦ constructibleCoordinateImage_bound (n+m) (n+(s+1)) b (cols a)
  let M := Finset.univ.sup c
  obtain ⟨h,dense⟩ := denseFibre_complexity n (s+1) M
  refine ⟨n+Fintype.card A*h, ?_⟩
  intro k _ _ S hS
  let Y (a : A) := (fun v : Vec k (n+m) ↦ v ∘ cols a) '' S
  have eq (a : A) (z : Vec k n) :
      {w | Fin.append z w ∈ Y a} = (fun x : Vec k m ↦ x ∘ a) '' {x | Fin.append z x ∈ S} := by
    ext w
    constructor
    · rintro ⟨v,hv,he⟩
      have head : v ∘ Fin.castAdd m = z := by
        funext j
        simpa [cols,Function.comp_def] using congrFun he (j.castAdd (s+1))
      refine ⟨v ∘ Fin.natAdd n, ?_, ?_⟩
      · change Fin.append z (v ∘ Fin.natAdd n) ∈ S
        rw [← head]
        simpa only [Function.comp_def,Fin.append_castAdd_natAdd] using hv
      · funext j
        simpa [cols,Function.comp_def,-Fin.natAdd_eq_addNat] using congrFun he (j.natAdd n)
    · rintro ⟨x,hx,rfl⟩
      refine ⟨Fin.append z x,hx,?_⟩
      funext i
      cases i using Fin.addCases <;> simp [cols,Function.comp_def,-Fin.natAdd_eq_addNat]
  let stratum (a : A) := {z : Vec k n | denseCoordinates {w | Fin.append z w ∈ Y a}}
  let e := (Fintype.equivFin A).symm
  have union : largeFibreLocus S s = ⋃ i, stratum (e i) := by
    ext z
    simp only [largeFibreLocus,Set.mem_ofPred_eq,Set.mem_iUnion,stratum,eq]
    constructor
    · intro large
      obtain ⟨a,ha⟩ := exists_dense_coordinate_projection _ large
      refine ⟨e.symm a, ?_⟩
      rw [e.apply_symm_apply]
      exact fun P van ↦ ha P (fun x hx ↦ van _ ⟨x,hx,rfl⟩)
    · rintro ⟨i,hi⟩ low
      obtain ⟨P,np,van⟩ := coordinate_equation_of_dimension _ low (Nat.lt_succ_self s) (e i)
      exact np (hi P (fun _ ⟨x,hx,hx'⟩ ↦ hx' ▸ van x hx))
  rw [union]
  exact complexity_iUnion_fin _ (fun i ↦ dense k _ ((image (e i) k S hS).enlarge
    (Finset.le_sup (Finset.mem_univ (e i)))))

/-- Constructible presentation of the exact nonempty fibre-dimension stratum.
The zero-dimensional stratum excludes empty fibres. -/
theorem fibreDimensionStratum_complexity (n m b t : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k (n+m))), complexity S b →
      complexity {z : Vec k n | let T := {x | Fin.append z x ∈ S}
                  T.Nonempty ∧ affineDim T = t} d := by
  obtain ⟨c,large⟩ := largeFibreLocus_complexity n m b t
  obtain ⟨q,small⟩ := constructibleComplement_bound n c
  cases t with
  | zero =>
    obtain ⟨p,nonempty⟩ := nonemptyFibre_complexity n m b
    refine ⟨p+q+p*q, fun k _ _ S hS ↦ ?_⟩
    convert (nonempty k S hS).inter (small k _ (large k S hS)) using 1
    ext z
    let T := {x | Fin.append z x ∈ S}
    change T.Nonempty ∧ affineDim T = 0 ↔ T.Nonempty ∧ ¬ ¬ dimAtMost T 0
    rw [not_not]
    apply and_congr_right
    intro hn
    constructor
    · exact fun hd ↦ Or.inr ⟨0,hd,le_rfl⟩
    · rintro (empty | ⟨d,hd,le⟩)
      · exact (hn.ne_empty empty).elim
      · have : d = 0 := by omega
        simpa [this] using hd
  | succ t =>
    obtain ⟨p,previous⟩ := largeFibreLocus_complexity n m b t
    refine ⟨p+q+p*q, fun k _ _ S hS ↦ ?_⟩
    convert (previous k S hS).inter (small k _ (large k S hS)) using 1
    ext z
    let T := {x | Fin.append z x ∈ S}
    change T.Nonempty ∧ affineDim T = ↑(t+1) ↔ ¬dimAtMost T t ∧ ¬ ¬dimAtMost T (↑(t+1 : ℕ))
    rw [not_not]
    constructor
    · rintro ⟨hn,hd⟩
      refine ⟨fun low ↦ ?_,Or.inr ⟨t+1,hd,le_rfl⟩⟩
      have h := affineDim_le_of_dimAtMost low
      rw [hd] at h
      exact (Nat.not_succ_le_self t) (by exact_mod_cast h)
    · rintro ⟨high,empty | ⟨d,hd,le⟩⟩
      · exact (high (Or.inl empty)).elim
      · have gt : ¬ (d:ℤ) ≤ t := fun low ↦ high (Or.inr ⟨d,hd,low⟩)
        have ne : T.Nonempty := Set.ne_empty_iff_nonempty.mp (fun h ↦ high (Or.inl h))
        exact ⟨ne,(show d = t+1 by omega) ▸ hd⟩

end DimensionGrowth
