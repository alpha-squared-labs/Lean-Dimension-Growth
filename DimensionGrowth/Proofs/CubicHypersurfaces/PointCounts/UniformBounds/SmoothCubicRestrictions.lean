/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! A general section with one more coordinate than the singular codimension
of a cubic is smooth. The argument takes place on one Grassmann chart. -/

public noncomputable section
open MvPolynomial Matrix Module
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n r s : ℕ}

private theorem chooseSmallFibres {h : ℕ} (pos : 0 < h) {ι : Type} [Fintype ι]
    (I : ι → Chart k (h+n)) (dim : ∀ i, dimAtMost (I i).carrier h) :
    ∃ W : Vec k h, ∀ i, dimAtMost {x : Vec k n | Fin.append W x ∈ (I i).carrier} 0 := by
  classical
  have cover (i : ι) : ∃ Y : Set (Vec k h), dimAtMost Y ((h-1:ℕ):ℤ) ∧
      largeFibreLocus (I i).carrier 0 ⊆ Y := by
    obtain ⟨b, bounded⟩ := (I i).exists_bound
    obtain ⟨_, large⟩ := largeFibreCover h n (h+n+b+1) (h-1) 0
    obtain ⟨Y, _, hd, sub⟩ := large k _ (Chart.complexity_carrier bounded) (by
      rw [show h-1+(0+1) = h by omega]; exact dim i)
    exact ⟨Y, hd, sub⟩
  choose Y hd includes using cover
  let order := (Fintype.equivFin ι).symm
  let bad := ⋃ j, Y (order j)
  have badDim := dimAtMost_iUnion_fin (fun j ↦ Y (order j)) (fun j ↦ hd (order j))
  obtain ⟨W,good⟩ : ∃ W : Vec k h, W ∉ bad := by
    by_contra! all
    have cap := affineDim_le_of_dimAtMost (d := h-1) (dimAtMost_subset
      (T := bad) (S := Set.univ) (fun x _ ↦ all x) badDim)
    rw [affineDim_univ] at cap
    have : h ≤ h-1 := by exact_mod_cast cap
    omega
  refine ⟨W, fun i ↦ ?_⟩
  by_contra large
  apply good (Set.mem_iUnion.mpr ⟨order.symm i, ?_⟩)
  simpa only [Equiv.apply_symm_apply] using includes i large

private def singularMarkedChart (F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i : Fin n) :
    Chart k (r*s+n) :=
  let p := Fin.natAdd (r*s) (m := n)
  (((singularChart F).meet ⟨[], [X i]⟩).pullCoordinates p).meet
    (pointIncidenceChart e (Fin.castAdd n) p)

omit [IsAlgClosed k] in
private theorem singularMarkedChart_mem (F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n)
    (i : Fin n) (W : Vec k (r*s)) (x : Vec k n) :
    Fin.append W x ∈ (singularMarkedChart F e i).carrier ↔
      x ∈ singularCone F ∧ x i ≠ 0 ∧ x ∈ chartSection e W := by
  rw [singularMarkedChart, Chart.meet_mem, Chart.pullCoordinates_mem, Chart.meet_mem,
    singularChart_carrier, pointIncidenceChart_mem]
  simp [Chart.carrier, Function.comp_def, and_assoc]

private theorem smoothMarked_dim (F : Poly k (n+1)) (nonzero : F ≠ 0)
    (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1)) (i j : Fin (n+1)) :
    dimAtMost (tangentChart F e i j).carrier ((n + r*s : ℕ):ℤ) := by
  obtain ⟨b,hb⟩ := (tangentChart F e i j).exists_bound
  apply incidence_dimension_over_tail _ ⟨_,Chart.complexity_carrier hb⟩ _
    (hypersurface_dimAtMost (d := n) nonzero)
  · intro z hz
    have eq : Fin.append (z ∘ Fin.castAdd (n+1)) (z ∘ Fin.natAdd ((r+1)*(s+1))) = z := Fin.append_castAdd_natAdd
    exact ((tangentChart_mem F e i j _ _).mp (eq.symm ▸ hz)).2.1
  · intro x
    let Z := {W : Vec k ((r+1)*(s+1)) | Fin.append W x ∈ (tangentChart F e i j).carrier}
    rcases Z.eq_empty_or_nonempty with empty | ⟨W, hW⟩
    · exact Or.inl empty
    have h := (tangentChart_mem F e i j W x).mp hW
    apply dimAtMost_subset _ (grassmannFlag_dimension e x (gradientAt F x)
      (fun zero ↦ h.2.2.2.1 (congrFun zero i)) (fun zero ↦ h.2.2.2.2 (congrFun zero j)))
    intro W hw
    have hx := (tangentChart_mem F e i j W x).mp hw
    exact ⟨hx.1, hx.2.2.1⟩

private theorem singularMarked_dim (F : Poly k n) (e : Fin (r+1) ⊕ Fin s ≃ Fin n)
    (i : Fin n) (dim : dimAtMost (singularCone F) s) :
    dimAtMost (singularMarkedChart F e i).carrier (((r+1)*s : ℕ):ℤ) := by
  obtain ⟨b,hb⟩ := (singularMarkedChart F e i).exists_bound
  have sum : s + ((r+1)*s - 1*s) = (r+1)*s := by rw [Nat.add_mul, one_mul]; omega
  apply (congrArg (fun d : ℕ ↦ dimAtMost (singularMarkedChart F e i).carrier (d:ℤ)) sum).mp
  apply incidence_dimension_over_tail _ ⟨_, Chart.complexity_carrier hb⟩ _ dim
  · intro z hz
    have eq : Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd ((r+1)*s)) = z := Fin.append_castAdd_natAdd
    exact ((singularMarkedChart_mem F e i _ _).mp (eq.symm ▸ hz)).1
  · intro x
    by_cases zero : x = 0
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun W hw ↦
        ((singularMarkedChart_mem F e i W x).mp hw).2.1 (congrFun zero i))
    let M := Matrix.of (fun _ : Fin 1 ↦ x)
    apply dimAtMost_subset _ (containingChart_geometry e M (linearIndependent_unique_iff.mpr zero)).2
    intro W hw
    exact (containingChart_iff_rows ..).mpr fun _ ↦ ((singularMarkedChart_mem F e i W x).mp hw).2.2

private theorem existsSmoothChart (F : Poly k (n+1)) (hom : F.IsHomogeneous 3) (nz : F ≠ 0)
    (sizes : (r+1)+(s+1) = n+1) (dim : dimAtMost (singularCone F) (s+1:ℕ)) :
    ∃ (L : Vec k (r+1) →ₗ[k] Vec k (n+1)), Function.Injective L ∧
      singularCone (linearPullback L F) ⊆ {0} := by
  classical
  let e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr sizes)
  let I := Sum.elim (singularMarkedChart F e) (fun p : Fin (n+1) × Fin (n+1) ↦ tangentChart F e p.1 p.2)
  obtain ⟨W, good⟩ := chooseSmallFibres (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos s)) I (by
    rintro (i | ⟨i,j⟩)
    · exact singularMarked_dim F e i dim
    · have degree := smoothMarked_dim F nz e i j
      have eq : n + r*s = (r+1)*(s+1) := by rw [Nat.add_mul, Nat.mul_add]; omega
      exact (congrArg (fun d : ℕ ↦ dimAtMost (tangentChart F e i j).carrier (d:ℤ)) eq).mp degree)
  let L := chartSectionMap e W
  have inj := chartSectionMap_injective (k := k) e W
  refine ⟨L, inj, fun y hy ↦ ?_⟩
  change y = 0
  by_contra ny
  let x := L y
  have nx : x ≠ 0 := fun hx ↦ ny (inj (hx.trans L.map_zero.symm))
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! all; exact nx (funext all)
  obtain ⟨on,orth⟩ := (singular_linearPullback_iff L F y).mp hy
  change eval x F = 0 at on
  have mem : x ∈ LinearMap.range L := ⟨y,rfl⟩
  have scaled (t : k) : t • x ∈ chartSection e W := (chartSectionMap_range e W).le ((LinearMap.range L).smul_mem t mem)
  by_cases singular : gradientAt F x = 0
  · apply puncturedLine_positiveDim _ x i hi _ (good (.inl i))
    intro t ht
    apply (singularMarkedChart_mem F e i W (t • x)).mpr
    refine ⟨⟨hom.eval_smul t x |>.trans (by rw [on,mul_zero]), fun j ↦ ?_⟩, mul_ne_zero ht hi, scaled t⟩
    exact congrFun ((cubicGradient_smul hom t x).trans (by rw [singular,smul_zero])) j
  · obtain ⟨j,hj⟩ : ∃ j, gradientAt F x j ≠ 0 := by by_contra! all; exact singular (funext all)
    apply puncturedLine_positiveDim _ x i hi _ (good (.inr (i,j)))
    intro t ht
    apply (tangentChart_mem F e i j W (t • x)).mpr
    refine ⟨scaled t, (hom.eval_smul t x).trans (by rw [on,mul_zero]), ?_, mul_ne_zero ht hi, ?_⟩
    · apply (chartInHyperplane_iff ..).mpr
      intro v hv
      rw [cubicGradient_smul hom]
      change v ⬝ᵥ (t^2 • gradientAt F x) = 0
      rw [dotProduct_smul, show v ⬝ᵥ gradientAt F x = 0 from orth v ((chartSectionMap_range e W).ge hv), smul_zero]
    · rw [cubicGradient_smul hom]
      exact mul_ne_zero (pow_ne_zero _ ht) hj

omit [IsAlgClosed k] in
private theorem cubicSingular_smul {F : Poly k n} (hom : F.IsHomogeneous 3)
    {x : Vec k n} (hx : x ∈ singularCone F) (t : k) : t • x ∈ singularCone F := by
  refine ⟨(hom.eval_smul t x).trans (by rw [hx.1, mul_zero]), fun j ↦ ?_⟩
  have g : gradientAt F x = 0 := funext hx.2
  exact congrFun ((cubicGradient_smul hom t x).trans (by rw [g, smul_zero])) j

/-- Smoothness over an algebraically closed field is preserved by its
canonical map to its algebraic closure, as required by `smoothTop`. -/
private theorem smoothBaseChange {G : Poly k n} (hs : singularCone G ⊆ {0}) :
    singularCone (geometric G) ⊆ {0} := by
  intro x hx
  let ι := algebraMap k (Alg k)
  choose y hy using fun i ↦ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Alg k)).2 (x i)
  have ex : ι ∘ y = x := funext hy
  obtain rfl := ex.symm
  have loc : y ∈ singularCone G := by
    refine ⟨ι.injective ?_, fun i ↦ ι.injective ?_⟩
    · rw [map_zero, map_eval]
      exact hx.1
    · rw [map_zero, map_eval, ← pderiv_map]
      exact hx.2 i
  have zero : y = 0 := hs loc
  change ι ∘ y = 0
  rw [zero]
  exact funext fun _ ↦ map_zero ι

private theorem smoothRestriction_of_linearMap {m : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k (m+1) →ₗ[k] Vec k n) (inj : Function.Injective L)
    (sing : singularCone (linearPullback L F) ⊆ {0}) : smoothRestriction F (m+1) := by
  let u (i : Fin (m+1)) := L (Pi.basisFun k (Fin (m+1)) i)
  have ind : LinearIndependent k u := (Pi.basisFun k (Fin (m+1))).linearIndependent.map' L
    (LinearMap.ker_eq_bot.mpr inj)
  have row (i : Fin n) : (fun j ↦ u j i) = L.toMatrix' i := by
    funext j
    simp only [u, Pi.basisFun_apply, LinearMap.toMatrix'_apply]
  have eq : restricted F u = linearPullback L F := by
    simp only [restricted,linearPullback, aeval_def,row]
    rfl
  let G := linearPullback L F
  have hg : G.IsHomogeneous 3 := homogeneous_linearPullback L hom
  have nz : G ≠ 0 := by
    intro zero
    let w : Vec k (m+1) := Pi.single 0 1
    have all : w ∈ singularCone G := ⟨by simp [zero], fun _ ↦ by simp [zero]⟩
    have bad : w = 0 := sing all
    have h := congrFun bad 0
    simp [w] at h
  refine ⟨u, ind, ?_, eq ▸ hg.totalDegree nz⟩
  rw [eq]
  change singularCone (geometric (homogeneousComponent G.totalDegree G)) ⊆ {0}
  rw [hg.totalDegree nz, homogeneousComponent_of_mem hg]
  exact smoothBaseChange sing

/-- The smooth-section part of HESS. A geometrically integral cubic of
singular codimension `c` has a smooth homogeneous cubic restriction in
`c+1` coordinates over the algebraic closure of the original field. -/
theorem cubicSmoothRestriction {K : Type} [Field K] [CharZero K] {n c : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (codim : singularCodim F c) : smoothRestriction (geometric F) (c+1) := by
  obtain ⟨s,dimension,size⟩ := codim
  subst n
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  cases s with
  | zero =>
    let L : Vec (Alg K) (c+1) →ₗ[Alg K] Vec (Alg K) (c+1) := LinearMap.id
    have eq : linearPullback L (geometric F) = geometric F :=
      MvPolynomial.funext fun u ↦ eval_linearPullback L u _
    apply smoothRestriction_of_linearMap hom L Function.injective_id
    rw [eq]
    intro x hx
    change x = 0
    by_contra nz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    apply puncturedLine_positiveDim (singularCone (geometric F)) x i hi (fun t _ ↦ cubicSingular_smul hom hx t)
    exact Or.inr ⟨0,dimension,le_rfl⟩
  | succ s =>
    obtain ⟨L,inj,clean⟩ := existsSmoothChart (geometric F) hom geo.2.ne_zero
      (r := c) (s := s) (by omega) (Or.inr ⟨s+1,dimension,le_rfl⟩)
    exact smoothRestriction_of_linearMap hom L inj clean

end DimensionGrowth
