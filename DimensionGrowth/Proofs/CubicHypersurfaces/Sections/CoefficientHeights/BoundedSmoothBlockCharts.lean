/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A finite integer list of Grassmann graphs contains a smooth eight-variable
section of every cubic of singular codimension at least seven. The grid bound
is fixed before the coefficients and the characteristic-zero ground field. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

private theorem boundedSmallFibres {h : ℕ} (n b : ℕ) (I : Type) [Fintype I] (pos : 0<h) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (Z : I → Chart k (h+n)),
      (∀ i,(Z i).bounded b) → (∀ i,dimAtMost (Z i).carrier h) →
      ∃ u : Fin h → Fin (D+1), ∀ i,dimAtMost {x | Fin.append (fun j ↦ ((u j).val:k)) x∈(Z i).carrier} 0 := by
  obtain ⟨c,large⟩ := largeFibreCover h n (h+n+b+1) (h-1) 0
  refine ⟨Fintype.card I*(c*c),?_⟩
  intro k _ _ _ Z bounded dim
  choose Y cz dy sub using fun i ↦ large k (Z i).carrier (Chart.complexity_carrier (bounded i)) (by
    rw [show h-1+(0+1)=h by omega];exact dim i)
  choose P nz deg van using fun i ↦ bounded_equation_of_dim_lt (Y i) (cz i) (dy i) (by omega)
  have degree : (∏ i,P i).totalDegree≤Fintype.card I*(c*c) :=
    (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum (fun i _ ↦ deg i)).trans (by simp))
  obtain ⟨u,hit⟩ := boundedPolynomialValue (∏ i,P i) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nz i) degree
  refine ⟨u,?_⟩
  intro i
  by_contra bad
  rw [map_prod,Finset.prod_ne_zero_iff] at hit
  exact hit i (Finset.mem_univ _) (van i _ (sub i bad))

private theorem markedBounds {k : Type} [Field k] {n s : ℕ} (F : Poly k n)
    (degree : F.totalDegree≤3) (e : Fin 8 ⊕ Fin s ≃ Fin n) (i j : Fin n) :
    (singularMarkedChart F e i).bounded (n+s+20) ∧ (tangentChart F e i j).bounded (n+s+20) := by
  have relax {l a d : ℕ} {U : Chart k l} (h : U.bounded a) (le : a≤d) : U.bounded d :=
    ⟨h.1.trans le,fun f hf ↦ (h.2 f hf).trans le⟩
  have nz : (⟨[],[X i]⟩ : Chart k n).bounded 1 := by
    refine ⟨by simp,?_⟩
    intro f hf
    obtain rfl : f=X i := by simpa using hf
    simp
  constructor
  · exact relax (Chart.bounded_meet (Chart.bounded_pullCoordinates
      (Chart.bounded_meet (singularChart_bounded_general degree) nz) _)
      (pointIncidenceChart_bounded ..)) (by omega)
  · let p := Fin.natAdd (8*s) (m:=n)
    have der (a : Fin n) : (rename p (pderiv a F)).totalDegree≤2 :=
      (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by omega))
    have eqs (l : Fin 8) : (tangentEquations F e l).totalDegree≤3 := by
      apply (totalDegree_add ..).trans (max_le _ ((der _).trans (by decide)))
      apply totalDegree_finsetSum_le
      intro v _
      exact (totalDegree_mul ..).trans (by rw [totalDegree_X];have bound := der (e (.inr v));dsimp only [p] at bound;omega)
    have bounded : (⟨rename p F :: List.ofFn (tangentEquations F e),[X (p i),rename p (pderiv j F)]⟩ :
        Chart k (8*s+n)).bounded 11 := by
      refine ⟨by simp,?_⟩
      intro f hf
      simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hf
      rcases hf with (rfl|⟨l,rfl⟩)|(rfl|rfl)
      · exact (totalDegree_rename_le ..).trans (degree.trans (by decide))
      · exact (eqs l).trans (by decide)
      · simp
      · exact (der j).trans (by decide)
    exact relax (Chart.bounded_meet (pointIncidenceChart_bounded ..) bounded) (by omega)

/-- A single finite graph family suffices for all cubics of singular
cone dimension at most the number of complementary coordinates. -/
theorem eightSmooth_integerChart (s : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k (8+(s+1))),
      F.IsHomogeneous 3 → F≠0 → dimAtMost (singularCone F) (s+1:ℕ) →
      ∃ u : Fin (8*(s+1)) → Fin (D+1), singularCone (linearPullback
        (chartSectionMap (finSumFinEquiv : Fin 8 ⊕ Fin (s+1) ≃ Fin (8+(s+1))) (fun j ↦ ((u j).val:k))) F)⊆{0} := by
  let n := 8+(s+1)
  let I := Fin n ⊕ (Fin n × Fin n)
  obtain ⟨D,select⟩ := boundedSmallFibres (h:=8*(s+1)) n (n+(s+1)+20) I (by omega)
  refine ⟨D,?_⟩
  intro k _ _ _ F hom nonzero dim
  let e : Fin 8 ⊕ Fin (s+1) ≃ Fin n := finSumFinEquiv
  let Z : I → Chart k (8*(s+1)+n) := Sum.elim (singularMarkedChart F e) (fun p ↦ tangentChart F e p.1 p.2)
  obtain ⟨u,good⟩ := select k Z (by
    rintro (i|⟨i,j⟩)
    · exact (markedBounds F hom.totalDegree_le e i i).1
    · exact (markedBounds F hom.totalDegree_le e i j).2) (by
    rintro (i|⟨i,j⟩)
    · exact singularMarked_dim F e i dim
    · have d := smoothMarked_dim (r:=7) (s:=s) (n:=8+s) F nonzero e i j
      rw [show (8+s)+7*s=8*(s+1) by omega] at d
      exact d)
  refine ⟨u,?_⟩
  let W (j) := ((u j).val:k)
  let L := chartSectionMap e W
  have inj := chartSectionMap_injective (k := k) e W
  intro y hy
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

end DimensionGrowth
