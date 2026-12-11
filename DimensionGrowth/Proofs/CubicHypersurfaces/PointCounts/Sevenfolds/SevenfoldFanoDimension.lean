/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.MarkedSpaceDimension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilSpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Dimension of the family of contained three-spaces through a fixed
nonzero witness on a cubic sevenfold. All marked incidences and dimension
bounds use the original vector and Grassmann coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- One proper equation on a vector space of rank d+1 bounds the affine
dimension of the section by d, also when expressed in the ambient coordinates. -/
theorem subspaceCut_dimension [Infinite k] {n d : ℕ} (L : Submodule k (Vec k n)) (F : Poly k n)
    (rank : finrank k L ≤ d+1) (proper : finrank k L = d+1 → ∃ x ∈ L, eval x F ≠ 0) :
    dimAtMost {x : Vec k n | x ∈ L ∧ eval x F = 0} d := by
  by_cases small : finrank k L ≤ d
  · exact dimAtMost_subset (fun _ h ↦ h.1) (T := (L : Set (Vec k n)))
      (Or.inr ⟨finrank k L,subspace_affineDim L,by exact_mod_cast small⟩)
  have size : finrank k L = d+1 := by omega
  let E := (finBasisOfFinrankEq k L size).equivFun.symm
  let J := L.subtype.comp E.toLinearMap
  obtain ⟨q,inv⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (L.subtype_injective.comp E.injective))
  have back (x) (hx : x ∈ L) : J (q x) = x := by
    obtain ⟨v,hv⟩ := E.surjective ⟨x,hx⟩
    have eq : J v = x := congrArg Subtype.val hv
    rw [← eq,show q (J v) = v from DFunLike.congr_fun inv v]
  obtain ⟨x,hx,nz⟩ := proper size
  have ne : linearPullback J F ≠ 0 := fun zero ↦ nz (by
    rw [← back x hx,← eval_linearPullback,zero,map_zero])
  let Z := {v : Vec k (d+1) | eval v (linearPullback J F) = 0}
  apply dimAtMost_of_affineDim_le _ ((linearImage_dimension_le Z _ q J ?_ ?_).trans
    (affineDim_le_of_dimAtMost (hypersurface_dimAtMost ne)))
  · intro v hv
    change eval (q v) (linearPullback J F) = 0
    rw [eval_linearPullback,back v hv.1,hv.2]
  · exact fun v hv ↦ back v hv.1

/-- No projective space of dimension at least five contained in the cubic meets O. -/
def sevenfoldAvoidsFiveSpaces (F : Poly k 9) (O : Set (Vec k 9)) : Prop :=
  ∀ (L : Submodule k (Vec k 9)), 6 ≤ finrank k L → (∀ x ∈ L, eval x F = 0) →
    ∀ x ∈ O, x ∉ L

/-- A six-dimensional affine sweep suffices. Through the first additional
marked point the tangents put every member in one space of rank at most six.
In rank six the cubic cuts this space properly. Two further independent
marked vectors determine a member in the resulting five-dimensional sweep. -/
theorem sevenfoldFanoFibre_dimension_of_sweep [IsAlgClosed k] [CharZero k]
    (e : ThreeSpacePivot) {F : Poly k 9} (hom : F.IsHomogeneous 3) {p : Vec k 9} (np : p ≠ 0)
    {b : ℕ} {O : Set (Vec k 9)} (comp : complexity O b) (avoid : sevenfoldAvoidsFiveSpaces F O)
    (Z : Set (Vec k 9)) (dim : dimAtMost Z 6)
    (sweep : ∀ W ∈ sevenfoldFanoFibre e F p O, chartSection e W ⊆ Z) :
    dimAtMost (sevenfoldFanoFibre e F p O) 4 := by
  classical
  let S := sevenfoldFanoFibre e F p O
  obtain ⟨_,bound⟩ := sevenfoldFanoFibre_complexity b
  obtain ⟨_,charts,_,_,union⟩ := bound k e F p O hom comp
  let U (i : Fin charts.length) := charts.get i
  have cover : S = ⋃ i, (U i).carrier := by
    ext W
    rw [Set.mem_iUnion]
    change W ∈ sevenfoldFanoFibre e F p O ↔ _
    rw [union]
    exact ⟨fun ⟨V,hV,hW⟩ ↦ by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hV; exact ⟨i,hW⟩,
      fun ⟨i,hW⟩ ↦ ⟨_,charts.get_mem i,hW⟩⟩
  change dimAtMost S 4
  rw [cover]
  apply dimAtMost_iUnion_fin
  intro i
  have member (W) (hW : W ∈ (U i).carrier) : W ∈ S := cover ▸ Set.mem_iUnion.mpr ⟨i,hW⟩
  let A := k ∙ p
  have one : finrank k A = 1 := finrank_span_singleton np
  have dA : dimAtMost (A : Set (Vec k 9)) 1 :=
    Or.inr ⟨1,(subspace_affineDim A).trans (by rw [one]),le_rfl⟩
  obtain ⟨H,hn,van⟩ := coordinate_equation_of_dimension (A : Set (Vec k 9)) dA (by decide : 1 < 4) (e ∘ Sum.inl)
  apply markedSpaceChart_dimension (h := 2) (U i) e Z dim (fun W hW ↦ sweep W (member W hW)) H hn (by decide)
  intro y hy L rank V flags
  rcases V.carrier.eq_empty_or_nonempty with empty | ⟨W₀,h₀⟩
  · exact Or.inl empty
  obtain ⟨onChart,_,inL⟩ := flags W₀ h₀
  obtain ⟨_,_,x,hx,onW⟩ := member W₀ onChart
  let Z' := {x : Vec k 9 | x ∈ L ∧ eval x F = 0}
  have small : dimAtMost Z' 5 := subspaceCut_dimension L F rank fun size ↦ by
    by_contra! zero
    exact avoid L size.ge zero x hx (inL ((chartSectionMap_range e W₀).ge onW))
  let A' := A ⊔ k ∙ y
  have growth : finrank k A < finrank k A' := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne le_sup_left (fun eq ↦ hy (van y (eq.symm ▸
      ((show k ∙ y ≤ A' from le_sup_right) (Submodule.mem_span_singleton_self y))))))
  apply anchoredSpaceChart_dimension (c := 1) e Z' small 2 A' (by omega) V
  intro W hW
  obtain ⟨hU,onY,inL⟩ := flags W hW
  have data := member W hU
  refine ⟨sup_le ?_ ?_,fun v hv ↦ ⟨inL ((chartSectionMap_range e W).ge hv),data.2.1 v hv⟩⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((chartSectionMap_range e W).ge data.1))
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((chartSectionMap_range e W).ge onY))

/-- The three tangent alternatives at a smooth witness, possibly outside O.
The first means the tangent section has been deleted. In the residual case
the factorization is needed only on the tangent hyperplane, and nonradicality
is tested on that same hyperplane. -/
def sevenfoldTangentCases (F : Poly k 9) (p : Vec k 9) (O : Set (Vec k 9)) : Prop :=
  let g := gradientAt F p
  (∀ x ∈ O, dot x g ≠ 0) ∨
    ((∃ v, dot v g = 0 ∧ eval v (polar F p) ≠ 0) ∧
      ∀ U ∈ {U : Submodule k (Vec k 9) | finrank k U = 7 ∧ ∀ v ∈ U, eval v F = 0},
        ∃ v ∈ U, dot v g ≠ 0) ∨
    ∃ l Q : Poly k 9, (∀ v, dot v g = 0 → eval v F = eval v l * eval v Q) ∧
      (∀ x ∈ O, dot x g = 0 → eval x l ≠ 0) ∧ ∃ v, dot v g = 0 ∧ dot v (gradientAt Q p) ≠ 0

/-- All three tangent alternatives give a parameter fibre of dimension at most
four. On a residual quadric its tangent at the witness and the original tangent
give two independent linear equations. The cubic cuts their intersection
properly whenever the family is nonempty. -/
theorem sevenfoldFanoFibre_dimension_of_tangent [IsAlgClosed k] [CharZero k]
    (e : ThreeSpacePivot) {F : Poly k 9} (hom : F.IsHomogeneous 3) {p : Vec k 9} (np : p ≠ 0)
    (onF : eval p F = 0) (smooth : gradientAt F p ≠ 0) {b : ℕ} {O : Set (Vec k 9)}
    (comp : complexity O b) (avoid : sevenfoldAvoidsFiveSpaces F O) (cases : sevenfoldTangentCases F p O) :
    dimAtMost (sevenfoldFanoFibre e F p O) 4 := by
  let S := sevenfoldFanoFibre e F p O
  change dimAtMost S 4
  rcases S.eq_empty_or_nonempty with empty | ⟨W₀,w₀⟩
  · exact Or.inl empty
  have directions (W) (hW : W ∈ S) : chartSection e W ⊆ cubicDirectionCone F p := by
    let V := LinearMap.range (chartSectionMap e W)
    have van (v) (hv : v ∈ V) := hW.2.1 v ((chartSectionMap_range e W).le hv)
    exact (chartSectionMap_range e W) ▸ containedSpace_subset_directionCone van ((chartSectionMap_range e W).ge hW.1)
  obtain ⟨x,hx,hW₀⟩ := w₀.2.2
  rcases cases with deleted | ⟨nonflat,noSix⟩ | ⟨l,Q,factor,off,normal⟩
  · exact (deleted x hx (directions W₀ w₀ hW₀).1).elim
  · apply sevenfoldFanoFibre_dimension_of_sweep e hom np comp avoid _ _ directions
    exact (tangentCubic_directionGeometry (d := 5) hom p onF smooth nonflat noSix).2
  let g := gradientAt F p
  let gQ := gradientAt Q p
  let T := LinearMap.ker (dotProductEquiv k (Fin 9) g)
  let L := T ⊓ LinearMap.ker (dotProductEquiv k (Fin 9) gQ)
  have kerTest (a v : Vec k 9) : v ∈ LinearMap.ker (dotProductEquiv k (Fin 9) a) ↔ dot v a = 0 := by
    change a ⬝ᵥ v = 0 ↔ v ⬝ᵥ a = 0
    rw [dotProduct_comm]
  have rT := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr smooth)
  rw [finrank_fin_fun] at rT
  have rL : finrank k L ≤ 7 := by
    obtain ⟨v,vt,nq⟩ := normal
    have strict : L < T := lt_of_le_of_ne inf_le_left fun eq ↦ nq ((kerTest gQ v).mp
      ((show v ∈ L from eq ▸ (kerTest g v).mpr vt).2))
    have lt := Submodule.finrank_lt_finrank_of_lt strict
    change finrank k T + 1 = 9 at rT
    omega
  have swept (W) (hW : W ∈ S) : chartSection e W ⊆ {v : Vec k 9 | v ∈ L ∧ eval v F = 0} := by
    let J := chartSectionMap e W
    obtain ⟨z,hz,onW⟩ := hW.2.2
    obtain ⟨u,ju⟩ := (chartSectionMap_range e W).ge onW
    have nl : linearPullback J l ≠ 0 := fun zero ↦ off z hz (directions W hW onW).1 (by
      rw [← ju,← eval_linearPullback,show linearPullback (chartSectionMap e W) l = 0 from zero,map_zero])
    have prodZero : linearPullback J l * linearPullback J Q = 0 := MvPolynomial.funext fun v ↦ by
      have mem : J v ∈ chartSection e W := chartVector_mem e W v
      rw [map_mul,eval_linearPullback,eval_linearPullback,← factor _ (directions W hW mem).1,hW.2.1 _ mem,map_zero]
    have qZero := (mul_eq_zero.mp prodZero).resolve_left nl
    have qVan (v) (hv : v ∈ LinearMap.range J) : eval v Q = 0 := by
      obtain ⟨a,rfl⟩ := hv
      rw [← eval_linearPullback,qZero,map_zero]
    intro v hv
    have tangent := polar_vanishes_on_subspace qVan ((chartSectionMap_range e W).ge hv) p
      ((chartSectionMap_range e W).ge hW.1)
    exact ⟨⟨(kerTest g v).mpr (directions W hW hv).1,(kerTest gQ v).mpr
      ((eval_polar_eq_dot_gradient ..).symm.trans tangent)⟩,hW.2.1 v hv⟩
  apply sevenfoldFanoFibre_dimension_of_sweep e hom np comp avoid _ _ swept
  apply subspaceCut_dimension L F rL
  intro size
  by_contra! zero
  exact avoid L (by omega) zero x hx (swept W₀ w₀ hW₀).1

/-- The geometric input still needed for the original point count in the sevenfold count with
large Gauss image. -/
def sevenfoldOpenTangentGeometry (K : Type) [Field K] [NumberField K] (ε L : ℝ) : Prop :=
  sevenfoldOpenGeometryWith K ε L fun F O ↦ sevenfoldAvoidsFiveSpaces (geometric F) O ∧
    ∀ p ∈ hypersurface F, p.rep ∉ singularCone F →
      sevenfoldTangentCases (geometric F) (extendVec (algebraMap K (Alg K)) p.rep) O

/-- A smooth rational point supplies a nonzero smooth vector on the geometric
hypersurface. Its original projective representative can be used throughout. -/
theorem geometric_smoothRepresentative {K : Type} [Field K] {n : ℕ} {F : Poly K n} {p : Point K n}
    (onF : p ∈ hypersurface F) (smooth : p.rep ∉ singularCone F) :
    let x := extendVec (algebraMap K (Alg K)) p.rep
    x ≠ 0 ∧ eval x (geometric F) = 0 ∧ gradientAt (geometric F) x ≠ 0 := by
  let ι := algebraMap K (Alg K)
  refine ⟨fun eq ↦ p.rep_ne_zero (funext fun j ↦ ι.injective ((congrFun eq j).trans (map_zero ι).symm)),
    (MvPolynomial.map_eval ι p.rep F).symm.trans ((show eval p.rep F = 0 from onF) ▸ map_zero ι),?_⟩
  intro zero
  apply smooth
  refine ⟨onF,fun i ↦ ι.injective ?_⟩
  have h := congrFun zero i
  change eval (extendVec ι p.rep) (pderiv i (map ι F)) = 0 at h
  rw [pderiv_map] at h
  exact ((MvPolynomial.map_eval ι p.rep _).trans h).trans (map_zero ι).symm

theorem sevenfoldOpenGeometry_of_tangents (K : Type) [Field K] [NumberField K] (ε L : ℝ)
    (geometry : sevenfoldOpenTangentGeometry K ε L) : sevenfoldOpenGeometry K ε L := by
  obtain ⟨b,M,A,c,hM,hA,hc,choose⟩ := geometry
  refine ⟨b,M,A,c,hM,hA,hc,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨O,comp,⟨avoid,cases⟩,uncovered⟩ := choose F B geo hB normal rank free scope
  refine ⟨O,comp,?_,uncovered⟩
  intro p onF smooth e
  obtain ⟨nz,van,regular⟩ := geometric_smoothRepresentative onF smooth
  exact sevenfoldFanoFibre_dimension_of_tangent e (geo.1.map _) nz van regular comp avoid (cases p onF smooth)

private def residualQuadricOnAmbient (A : Mat k 8) : Poly k 9 :=
  ∑ i, ∑ j, C (A i j) * X i.castSucc * X j.castSucc

private theorem residualQuadric_value (A : Mat k 8) (x : Vec k 9) :
    eval x (residualQuadricOnAmbient A) = (x ∘ Fin.castSucc) ⬝ᵥ (A *ᵥ (x ∘ Fin.castSucc)) := by
  simp only [residualQuadricOnAmbient,map_sum,map_mul,eval_C,eval_X,dotProduct,Matrix.mulVec,Finset.mul_sum,
    Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem residualQuadric_gradient (A : Mat k 8) (sym : A.IsSymm) (x : Vec k 9) :
    gradientAt (residualQuadricOnAmbient A) x =
      Fin.snoc (fun i ↦ 2*(A *ᵥ (x ∘ Fin.castSucc)) i) 0 := by
  classical
  funext a
  cases a using Fin.lastCases with
  | last =>
    simp only [gradientAt,residualQuadricOnAmbient,map_sum,pderiv_mul,pderiv_C,
      pderiv_X_of_ne (Fin.castSucc_ne_last _),zero_mul,mul_zero,zero_add,Finset.sum_const_zero,
      map_zero,Fin.snoc_last]
  | cast l =>
    have entry (i : Fin 8) : eval x (pderiv l.castSucc (X i.castSucc)) = if i = l then 1 else 0 := by
      by_cases eq : i = l
      · subst i; simp only [pderiv_X_self,map_one,ite_true]
      · simp [pderiv_X_of_ne ((Fin.castSucc_injective 8).ne eq),eq]
    simp only [gradientAt,residualQuadricOnAmbient,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,
      map_add,map_mul,eval_C,eval_X,entry,
      Fin.snoc_castSucc,Matrix.mulVec,dotProduct,Function.comp_apply]
    simp only [Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
    rw [two_mul]
    simp only [← sym.apply l]

/-- In pencil coordinates an 8-by-8 residual matrix of entry degree ≤ 3
leaves at most 24 exceptional finite parameters. At all other members,
the tangent-hyperplane equation at the witness and removal of the base
six-space give the residual alternative used in the point-fibre proof. -/
theorem sevenfoldTangentCases_of_residualPencil [CharZero k] (j : Fin 8) (F : Poly k 9)
    (M : Matrix (Fin 8) (Fin 8) (Polynomial k)) (sym : M.IsSymm) (degree : ∀ a b, (M a b).natDegree ≤ 3)
    (factor : pencilRestriction j F = Polynomial.C (X j) * residualMatrixFamily M) :
    ∃ bad : Finset k, bad.card ≤ 24 ∧ ∀ t ∉ bad, ∀ (v : Vec k 8) (O : Set (Vec k 9)),
      let p := Fin.snoc v (t*v j)
      (∀ x, dot x (gradientAt F p) = 0 ↔ x (Fin.last 8) = t*x j.castSucc) →
      (∀ x ∈ O, x (Fin.last 8) = t*x j.castSucc → x j.castSucc ≠ 0) → sevenfoldTangentCases F p O := by
  obtain ⟨bad,size,good⟩ := residualPencil_regularWitness j F M sym degree factor
  refine ⟨bad,size,?_⟩
  intro t ht v O p tangent off
  let A := M.map (Polynomial.evalRingHom t)
  have normal : gradientAt F p (Fin.last 8) ≠ 0 := by
    intro zero
    have van : dot (Pi.single (Fin.last 8) 1) (gradientAt F p) = 0 := by
      change Pi.single (Fin.last 8) 1 ⬝ᵥ gradientAt F p = 0
      rw [single_dotProduct,one_mul,zero]
    have eq := (tangent _).mp van
    rw [Pi.single_eq_same,Pi.single_eq_of_ne j.castSucc_ne_last,mul_zero] at eq
    exact one_ne_zero eq
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (good t ht v normal)
  refine Or.inr (Or.inr ⟨X j.castSucc,residualQuadricOnAmbient A,?_,?_,?_⟩)
  · intro x hx
    let w := x ∘ Fin.castSucc
    have rep : Fin.snoc w (t*w j) = x := by
      funext i
      cases i using Fin.lastCases with
      | last => exact (Fin.snoc_last ..).trans ((tangent x).mp hx).symm
      | cast i => exact Fin.snoc_castSucc (α := fun _ ↦ k) (t*w j) w i
    have value := residualPencil_memberValue j F M factor t w
    rw [rep] at value
    rw [residualQuadric_value,eval_X]
    exact value
  · exact fun x hx tx ↦ by simpa only [eval_X] using off x hx ((tangent x).mp tx)
  let u : Vec k 8 := Pi.single a 1
  refine ⟨Fin.snoc u (t*u j),(tangent _).mpr (by rw [Fin.snoc_last,Fin.snoc_castSucc]),?_⟩
  rw [residualQuadric_gradient A (sym.map _) p]
  change (∑ i : Fin 9, _ * _) ≠ 0
  rw [Fin.sum_univ_castSucc]
  have piv : p ∘ Fin.castSucc = v := by funext i; exact Fin.snoc_castSucc (α := fun _ ↦ k) (t*v j) v i
  simpa only [Fin.snoc_castSucc,Fin.snoc_last,piv,u,Pi.single_apply,ite_mul,zero_mul,one_mul,
    mul_zero,add_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    mul_ne_zero (two_ne_zero : (2:k) ≠ 0) (show (A *ᵥ v) a ≠ 0 from ha)

end DimensionGrowth
