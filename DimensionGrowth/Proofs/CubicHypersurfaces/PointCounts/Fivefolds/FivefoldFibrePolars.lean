/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibreDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre

/-! The heavy part of a weighted cubic is affine-linear on every light
fibre. The actual differences therefore give a space of quadratic forms
vanishing at its base point, of exactly the same dimension. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m h : ℕ}

theorem heavyPartial_lightVars {G : Poly k n} {w : Vec ℝ n} (hom : G.IsHomogeneous 3)
    (weights : normalWeights G w) {p i : Fin n} (hp : 1/2 < w p)
    (hi : i ∈ (pderiv p G).vars) : w i < 1/2 := by
  obtain ⟨a,ha,supp⟩ := (mem_vars_iff_mem_support i).mp hi
  obtain ⟨j,l,rfl,cost⟩ := cubicPartial_weightedPair hom weights p a ha
  have choice : i = j ∨ i = l := by
    by_contra! away
    exact (Finsupp.mem_support_iff.mp supp) (by simp [away.1.symm,away.2.symm])
  rcases choice with rfl | rfl
  · linarith [(weights.1 l).1]
  · linarith [(weights.1 j).1]

/-- Directional derivative in the indicated quotient coordinates. -/
def fibrePolarMap (G : Poly k n) (top : Fin h → Fin n) : Vec k h →ₗ[k] Poly k n :=
  Fintype.linearCombination k (fun i ↦ pderiv (top i) G)

theorem fibrePolarMap_injective {G : Poly k n} (rank : effective G = n)
    {top : Fin h → Fin n} (inj : Function.Injective top) : Function.Injective (fibrePolarMap G top) := by
  have li : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  exact (li.comp top inj).fintypeLinearCombination_injective

theorem heavyFibre_eval_sub [CharZero k] {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (top : Fin h → Fin n)
    (inj : Function.Injective top) (heavy : ∀ i, 1/2 < w (top i))
    {z y : Vec k n} (same : ∀ i, i ∉ Set.range top → z i = y i) :
    eval z G - eval y G = eval y (fibrePolarMap G top ((z-y) ∘ top)) := by
  classical
  let Q (i : Fin h) := pderiv (top i) G
  have outside (i j : Fin h) : top i ∉ (Q j).vars := fun hi ↦
    (not_lt_of_ge (heavy i).le) (heavyPartial_lightVars hom weights (heavy j) hi)
  have fixed (j : Fin h) : eval z (Q j) = eval y (Q j) :=
    eval₂Hom_congr' rfl (fun i hi _ ↦ same i (by rintro ⟨p,rfl⟩; exact outside p j hi)) rfl
  let R := G - ∑ j, X (top j) * Q j
  have derivative (p : Fin h) : pderiv (top p) R = 0 := by
    change pderiv (top p) (G - ∑ j, X (top j) * Q j) = 0
    rw [map_sub,map_sum,sub_eq_zero,Finset.sum_eq_single p]
    · simp only [pderiv_mul,pderiv_X_self,one_mul,pderiv_eq_zero_of_notMem_vars (outside p p),
        mul_zero,add_zero,Q]
    · intro j _ ne
      simp only [pderiv_mul,pderiv_X_of_ne (inj.ne ne),pderiv_eq_zero_of_notMem_vars (outside p j),
        zero_mul,mul_zero,add_zero]
    · simp
  have vert : z-y ∈ vertex R := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hit : i ∈ Set.range top
    · obtain ⟨j,rfl⟩ := hit
      rw [derivative,smul_zero]
    · simp [Pi.sub_apply,same i hit]
  have eq := eval_add_vertex R vert y 1
  simp only [one_smul,add_sub_cancel] at eq
  simp only [R,map_sub,map_sum,map_mul,eval_X,fixed] at eq
  change _ = eval y (∑ i, ((z-y) (top i)) • Q i)
  simp only [Pi.sub_apply,smul_eq_C_mul,map_sum,map_mul,eval_C,sub_mul,Finset.sum_sub_distrib]
  linear_combination eq

def fibrePolarSpace (G : Poly k n) (S : Set (Vec k n)) (y : Vec k n)
    (base : Fin m → Fin n) (top : Fin h → Fin n) : Submodule k (Poly k n) :=
  (fibreDifferenceSpan S y base top).map (fibrePolarMap G top)

theorem fibrePolarSpace_finrank {G : Poly k n} (rank : effective G = n)
    (S : Set (Vec k n)) (y : Vec k n) (base : Fin m → Fin n) {top : Fin h → Fin n}
    (inj : Function.Injective top) :
    finrank k (fibrePolarSpace G S y base top) = finrank k (fibreDifferenceSpan S y base top) :=
  (Submodule.equivMapOfInjective _ (fibrePolarMap_injective rank inj) _).finrank_eq.symm

theorem fibrePolarSpace_vanishes [CharZero k] {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    {S : Set (Vec k n)} (zeros : ∀ z ∈ S, eval z G = 0) {y : Vec k n} (hy : y ∈ S)
    (base : Fin m → Fin n) (top : Fin h → Fin n) (inj : Function.Injective top)
    (cover : ∀ i, i ∈ Set.range base ∨ i ∈ Set.range top) (heavy : ∀ i, 1/2 < w (top i)) :
    fibrePolarSpace G S y base top ≤ LinearMap.ker (aeval (R := k) y).toLinearMap := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,⟨hz,same⟩,rfl⟩
  have eq := heavyFibre_eval_sub hom weights top inj heavy (z := z) (y := y) (fun i outside ↦ by
    obtain ⟨j,rfl⟩ := (cover i).resolve_right outside
    exact congrFun same j)
  change eval y _ = 0
  rw [← eq,zeros z hz,zeros y hy,sub_self]

/-- At a regular heavy evaluation, a difference span of codimension at
most one is the entire evaluation kernel. Every member of the system
through the point is then a combination of actual differences. -/
theorem fibreDifferenceSpan_eq_kernel [CharZero k] {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    {S : Set (Vec k n)} (zeros : ∀ z ∈ S, eval z G = 0) {y : Vec k n} (hy : y ∈ S)
    (base : Fin m → Fin n) (top : Fin h → Fin n) (inj : Function.Injective top)
    (cover : ∀ i, i ∈ Set.range base ∨ i ∈ Set.range top) (heavy : ∀ i, 1/2 < w (top i))
    (big : h ≤ finrank k (fibreDifferenceSpan S y base top)+1)
    (regular : ∃ i, eval y (pderiv (top i) G) ≠ 0) :
    fibreDifferenceSpan S y base top =
      LinearMap.ker ((aeval (R := k) y).toLinearMap.comp (fibrePolarMap G top)) := by
  let f := (aeval (R := k) y).toLinearMap.comp (fibrePolarMap G top)
  have nz : f ≠ 0 := by
    obtain ⟨i,hi⟩ := regular
    intro z
    apply hi
    have ev : f (Pi.single i 1) = 0 := DFunLike.congr_fun z _
    simpa [f,fibrePolarMap,Fintype.linearCombination_apply_single,aeval_eq_eval] using ev
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [finrank_fin_fun] at dim
  apply Submodule.eq_of_le_of_finrank_le _ (show finrank k f.ker ≤ _ by omega)
  intro v hv
  exact fibrePolarSpace_vanishes hom weights zeros hy base top inj cover heavy ⟨v,hv,rfl⟩

theorem fibrePolarSpace_eq_vanishingSystem {G : Poly k n} {S : Set (Vec k n)} {y : Vec k n}
    {base : Fin m → Fin n} {top : Fin h → Fin n}
    (full : fibreDifferenceSpan S y base top =
      LinearMap.ker ((aeval (R := k) y).toLinearMap.comp (fibrePolarMap G top))) :
    fibrePolarSpace G S y base top =
      LinearMap.range (fibrePolarMap G top) ⊓ LinearMap.ker (aeval (R := k) y).toLinearMap := by
  ext Q
  change (∃ a ∈ fibreDifferenceSpan S y base top, fibrePolarMap G top a = Q) ↔ _
  rw [full]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,ha⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,ha,rfl⟩

def sortedFibreIsKernel (G : Poly k (m+h)) (S : Set (Vec k (m+h))) (y : Vec k (m+h))
    (σ : Equiv.Perm (Fin (m+h))) : Prop :=
  let base (i : Fin m) := σ (i.castAdd h)
  let top (i : Fin h) := σ (Fin.natAdd m i)
  fibreDifferenceSpan S y base top = LinearMap.ker ((aeval (R := k) y).toLinearMap.comp (fibrePolarMap G top))

theorem sortedFibreIsKernel_of_rank [CharZero k] {G : Poly k (m+h)} {w : Vec ℝ (m+h)}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    {S : Set (Vec k (m+h))} (zeros : ∀ z ∈ S, eval z G = 0) {y : Vec k (m+h)} (hy : y ∈ S)
    (σ : Equiv.Perm (Fin (m+h))) (heavy : ∀ i : Fin h, 1/2 < w (σ (Fin.natAdd m i)))
    (big : h ≤ finrank k (fibreDifferenceSpan S y (fun i : Fin m ↦ σ (i.castAdd h))
      (fun i : Fin h ↦ σ (Fin.natAdd m i)))+1)
    (reg : ∃ i : Fin h, eval y (pderiv (σ (Fin.natAdd m i)) G) ≠ 0) :
    sortedFibreIsKernel (m := m) (h := h) G S y σ :=
  fibreDifferenceSpan_eq_kernel hom weights zeros hy _ _ (σ.injective.comp (Fin.natAdd_injective h m))
    (sortedBlocks_cover σ) heavy big reg

end DimensionGrowth
