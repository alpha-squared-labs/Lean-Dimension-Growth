/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! Dimension and equation budgets for incidences in two blocks of affine
coordinates. The last block is the base of the projection. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem affineDim_le_of_dimAtMost {m d : ℕ} {S : Set (Vec k m)} (h : dimAtMost S d) :
    affineDim S ≤ (d : WithBot ℕ∞) := by
  rcases h with rfl | ⟨r, eq, le⟩
  · rw [affineDim, vanishingIdeal_empty, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · rw [eq]; exact_mod_cast (show r ≤ d by omega)

theorem dimAtMost_subset {m d : ℕ} {S T : Set (Vec k m)} (sub : S ⊆ T) (h : dimAtMost T d) :
    dimAtMost S d := dimAtMost_of_affineDim_le S ((affineDim_mono sub).trans (affineDim_le_of_dimAtMost h))

theorem coordinateImage_dimAtMost {m n d : ℕ} {S : Set (Vec k n)} (hd : dimAtMost S d)
    (p : Fin m → Fin n) : dimAtMost ((fun z : Vec k n ↦ z ∘ p) '' S) d := by
  apply dimAtMost_of_coordinate_equations
  intro a
  obtain ⟨P, hn, van⟩ := coordinate_equation_of_dimension S hd (Nat.lt_succ_self d) (p ∘ a)
  exact ⟨P, hn, fun _ ⟨z, hz, eq⟩ ↦ eq ▸ van z hz⟩

theorem dimAtMost_zero_of_finite {n : ℕ} {S : Set (Vec k n)} (hs : S.Finite) : dimAtMost S 0 := by
  classical
  apply dimAtMost_of_coordinate_equations (d := 0)
  intro a
  let f (z : Vec k n) := (X (0 : Fin 1) - C (z (a 0)) : Poly k 1)
  have nz (z) : f z ≠ 0 := by
    intro eq
    have h := congrArg totalDegree (sub_eq_zero.mp eq)
    simp at h
  refine ⟨∏ z ∈ hs.toFinset, f z, Finset.prod_ne_zero_iff.mpr (fun z _ ↦ nz z), ?_⟩
  intro x hx
  rw [map_prod]
  exact Finset.prod_eq_zero (hs.mem_toFinset.mpr hx) (by simp [f])

theorem hypersurface_dimAtMost [Infinite k] {d : ℕ} {F : Poly k (d+1)} (hn : F ≠ 0) :
    dimAtMost {x | eval x F = 0} d := by
  let S := {x | eval x F = 0}
  have ambient := dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ (d+1)))
  rcases ambient with empty | ⟨r, eq, _⟩
  · exact Or.inl empty
  have drop := dimension_drop_of_equation S F hn (fun _ h ↦ h)
  rw [eq] at drop
  have : r + 1 ≤ d + 1 := by exact_mod_cast drop
  exact Or.inr ⟨r, eq, by omega⟩

def Chart.pullCoordinates {m n : ℕ} (U : Chart k n) (a : Fin n → Fin m) : Chart k m :=
  ⟨U.equations.map (rename a), U.inequations.map (rename a)⟩

theorem Chart.pullCoordinates_mem {m n : ℕ} (U : Chart k n) (a : Fin n → Fin m) (z : Vec k m) :
    z ∈ (U.pullCoordinates a).carrier ↔ z ∘ a ∈ U.carrier := by
  simp [Chart.carrier, Chart.pullCoordinates, eval_rename]

theorem Chart.bounded_pullCoordinates {m n b : ℕ} {U : Chart k n} (h : U.bounded b)
    (a : Fin n → Fin m) : (U.pullCoordinates a).bounded b := by
  refine ⟨by simpa [Chart.pullCoordinates] using h.1, ?_⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ : ∃ f ∈ U.equations ++ U.inequations, rename a f = g := by
    simpa only [Chart.pullCoordinates, ← List.map_append, List.mem_map] using hg
  exact (totalDegree_rename_le ..).trans (h.2 _ hf)

def Chart.meet {n : ℕ} (U V : Chart k n) : Chart k n :=
  ⟨U.equations ++ V.equations, U.inequations ++ V.inequations⟩

theorem Chart.meet_mem {n : ℕ} (U V : Chart k n) (z : Vec k n) :
    z ∈ (U.meet V).carrier ↔ z ∈ U.carrier ∧ z ∈ V.carrier := by
  simp only [Chart.meet, Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_append]
  tauto

theorem Chart.bounded_meet {n b c : ℕ} {U V : Chart k n} (h : U.bounded b) (g : V.bounded c) :
    (U.meet V).bounded (b+c) := by
  refine ⟨?_, ?_⟩
  · have := h.1; have := g.1
    simp only [Chart.meet, List.length_append]; omega
  · intro p hp
    simp only [Chart.meet, List.mem_append] at hp
    rcases hp with (hu | hv) | (hu | hv)
    · exact (h.2 _ (List.mem_append_left _ hu)).trans (Nat.le_add_right ..)
    · exact (g.2 _ (List.mem_append_left _ hv)).trans (Nat.le_add_left ..)
    · exact (h.2 _ (List.mem_append_right _ hu)).trans (Nat.le_add_right ..)
    · exact (g.2 _ (List.mem_append_right _ hv)).trans (Nat.le_add_left ..)

theorem Chart.complexity_carrier {n b : ℕ} {U : Chart k n} (h : U.bounded b) :
    complexity U.carrier (n+b+1) := by
  refine ⟨by omega, [U], by simp, ?_, by simp⟩
  intro V hV
  obtain rfl := List.mem_singleton.mp hV
  exact ⟨h.1.trans (by omega), fun f hf ↦ (h.2 f hf).trans (by omega)⟩

theorem Chart.exists_bound {n : ℕ} (U : Chart k n) : ∃ b, U.bounded b := by
  classical
  let t := (U.equations ++ U.inequations).toFinset
  exact ⟨U.equations.length + U.inequations.length + t.sup totalDegree, Nat.le_add_right ..,
    fun f hf ↦ (Finset.le_sup (f := totalDegree) (show f ∈ t from List.mem_toFinset.mpr hf)).trans
      (Nat.le_add_left ..)⟩

/-- A constructible incidence whose last block lies in S of dimension d
and whose first-block slices have dimension at most e has dimension at
most d+e. The hypotheses use slices in their original coordinates. -/
theorem incidence_dimension_over_tail [IsAlgClosed k] {m n d e : ℕ} (Z : Set (Vec k (m+n)))
    (cz : ∃ b, complexity Z b) (S : Set (Vec k n)) (hd : dimAtMost S d)
    (base : ∀ z ∈ Z, z ∘ Fin.natAdd m ∈ S)
    (slices : ∀ y : Vec k n, dimAtMost {u | Fin.append u y ∈ Z} e) :
    dimAtMost Z ((d+e : ℕ) : ℤ) := by
  let f (i : Fin n) : Poly k (m+n) := X (i.natAdd m)
  have hbase : (fun z i ↦ eval z (f i)) '' Z ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [f, Function.comp_def, -Fin.natAdd_eq_addNat] using base z hz
  have fib (y : Vec k n) : dimAtMost {z | z ∈ Z ∧ ∀ i, eval z (f i) = y i} e := by
    let T := {u | Fin.append u y ∈ Z}
    let F : Fin (m+n) → Poly k (m+0) := Fin.append (fun i : Fin m ↦ X (i.castAdd 0)) (C ∘ y)
    have sub : {z | z ∈ Z ∧ ∀ i, eval z (f i) = y i} ⊆ parametrizedImage T F := by
      rintro z ⟨hz, eq⟩
      have ey : (fun i ↦ z (i.natAdd m)) = y := by simpa [f] using funext eq
      let u := fun i ↦ z (Fin.castAdd n i)
      have recon : Fin.append u y = z := by rw [← ey]; exact Fin.append_castAdd_natAdd
      have hu : u ∈ T := by change Fin.append u y ∈ Z; rwa [recon]
      refine ⟨u, hu, Fin.elim0, ?_⟩
      rw [← recon]
      funext i
      cases i using Fin.addCases <;> simp [F, -Fin.natAdd_eq_addNat]
    apply dimAtMost_of_affineDim_le
    exact (affineDim_mono sub).trans ((parametrizedImage_dimension T F).trans (by
      simpa only [Nat.cast_zero, add_zero, T] using affineDim_le_of_dimAtMost (slices y)))
  apply dimAtMost_of_affineDim_le
  apply (constructible_fibre_dimension Z cz f fib).trans
  simpa only [Nat.cast_add] using add_le_add_left ((affineDim_mono hbase).trans (affineDim_le_of_dimAtMost hd)) (e : WithBot ℕ∞)

def Chart.product {m n : ℕ} (U : Chart k m) (V : Chart k n) : Chart k (m+n) :=
  (U.pullCoordinates (Fin.castAdd n)).meet (V.pullCoordinates (Fin.natAdd m))

theorem Chart.product_mem {m n : ℕ} (U : Chart k m) (V : Chart k n) (z : Vec k (m+n)) :
    z ∈ (U.product V).carrier ↔ z ∘ Fin.castAdd n ∈ U.carrier ∧ z ∘ Fin.natAdd m ∈ V.carrier := by
  simp only [Chart.product, Chart.meet_mem, Chart.pullCoordinates_mem]

theorem Chart.product_dimension [IsAlgClosed k] {m n d e : ℕ} (U : Chart k m) (V : Chart k n)
    (hu : dimAtMost U.carrier d) (hv : dimAtMost V.carrier e) :
    dimAtMost (U.product V).carrier ((d+e : ℕ) : ℤ) := by
  obtain ⟨b, hb⟩ := (U.product V).exists_bound
  rw [Nat.add_comm d e]
  apply incidence_dimension_over_tail _ ⟨_, Chart.complexity_carrier hb⟩ V.carrier hv
    (fun z hz ↦ ((U.product_mem V z).mp hz).2)
  intro y
  apply dimAtMost_subset _ hu
  intro x hx
  simpa only [Function.comp_def, Fin.append_left] using ((U.product_mem V _).mp hx).1

end DimensionGrowth
