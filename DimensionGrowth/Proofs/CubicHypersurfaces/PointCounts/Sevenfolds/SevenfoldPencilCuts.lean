/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicResidualMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exceptional hyperplane sections of the pencil through a contained
geometric six-space. The coordinates used to construct the matrix may vary
with that space. The exceptional sections are linear forms on the original
ambient vector space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem gradientPair_pullback {m n : ℕ} (E : Vec k m →ₗ[k] Vec k n) (F : Poly k n)
    (x p : Vec k m) : dot x (gradientAt (linearPullback E F) p) = dot (E x) (gradientAt F (E p)) := by
  rw [← eval_polar_eq_dot_gradient,polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient]

/-- The alternatives concern the tangent hyperplane and its polar restriction.
Transporting the good locus by the same linear equivalence preserves all three. -/
theorem sevenfoldTangentCases_change (E : Vec k 9 ≃ₗ[k] Vec k 9) (F : Poly k 9)
    (p : Vec k 9) (O : Set (Vec k 9)) (cases : sevenfoldTangentCases (linearPullback E.toLinearMap F) p (E ⁻¹' O)) :
    sevenfoldTangentCases F (E p) O := by
  have tang (v) := gradientPair_pullback E.toLinearMap F v p
  rcases cases with deleted | ⟨⟨v,vt,nonflat⟩,avoid⟩ | ⟨l,Q,mul,off,v,vt,regular⟩
  · apply Or.inl
    intro x hx
    obtain ⟨v,rfl⟩ := E.surjective x
    exact fun zero ↦ deleted v hx ((tang v).trans zero)
  · apply Or.inr ∘ Or.inl
    refine ⟨⟨E v,(tang v).symm.trans vt,?_⟩,?_⟩
    · rwa [polar_linearPullback,eval_linearPullback] at nonflat
    intro U hU
    let V := U.map E.symm.toLinearMap
    have rV : finrank k V = 7 := (LinearEquiv.finrank_map_eq E.symm U).trans hU.1
    have vV (z) (hz : z ∈ V) : E z ∈ U := by
      obtain ⟨x,hx,rfl⟩ := hz
      change E (E.symm x) ∈ U
      rw [E.apply_symm_apply]
      exact hx
    obtain ⟨z,hz,notTan⟩ := avoid V ⟨rV,fun z hz ↦ (eval_linearPullback _ _ _).trans (hU.2 _ (vV z hz))⟩
    exact ⟨E z,vV z hz,fun zero ↦ notTan ((tang z).trans zero)⟩
  · apply Or.inr ∘ Or.inr
    refine ⟨linearPullback E.symm.toLinearMap l,linearPullback E.symm.toLinearMap Q,?_,?_,
      E v,(tang v).symm.trans vt,?_⟩
    · intro x hx
      obtain ⟨u,rfl⟩ := E.surjective x
      simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap,E.symm_apply_apply] using mul u ((tang u).trans hx)
    · intro x hx tx
      obtain ⟨u,rfl⟩ := E.surjective x
      simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap,E.symm_apply_apply] using off u hx ((tang u).trans tx)
    · simpa only [gradientPair_pullback,LinearEquiv.coe_toLinearMap,E.symm_apply_apply] using regular

/-- Adapt coordinates to any given vector seven-space over its own field.
The pullback of the space is exactly the vanishing of the last two coordinates. -/
theorem sevenfoldPencil_coordinates (L : Submodule k (Vec k 9)) (rank : finrank k L = 7) :
    ∃ E : Vec k 9 ≃ₗ[k] Vec k 9, ∀ x, E x ∈ L ↔ x (Fin.last 7).castSucc = 0 ∧ x (Fin.last 8) = 0 := by
  classical
  let yIndex := Fin.last 7
  let f : Vec k 9 →ₗ[k] Vec k 2 := LinearMap.funLeft k k ![yIndex.castSucc,Fin.last 8]
  have ker (x) : x ∈ LinearMap.ker f ↔ x yIndex.castSucc = 0 ∧ x (Fin.last 8) = 0 := by
    change f x = 0 ↔ _
    exact ⟨fun h ↦ ⟨congrFun h 0,congrFun h 1⟩,fun ⟨hy,hz⟩ ↦ by funext i; fin_cases i <;> assumption⟩
  have onto : Function.Surjective f := by
    intro w
    let x : Vec k 9 := fun i ↦ if i = yIndex.castSucc then w 0 else w 1
    refine ⟨x,?_⟩
    funext i
    fin_cases i
    · change x yIndex.castSucc = w 0; simp [x]
    · change x (Fin.last 8) = w 1; simp only [x,Ne.symm yIndex.castSucc_ne_last,ite_false]
  have dimension := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimension
  let h : LinearMap.ker f ≃ₗ[k] L := LinearEquiv.ofFinrankEq _ _ (by omega)
  obtain ⟨E,restrictEq⟩ := Submodule.exists_linearEquiv_restrict_eq h
  refine ⟨E,fun x ↦ ?_⟩
  rw [← ker]
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := h.surjective ⟨E x,hx⟩
    have eq : (v : Vec k 9) = x := E.injective ((restrictEq v).symm.trans (congrArg Subtype.val hv))
    exact eq ▸ v.property
  · intro hx
    exact (restrictEq ⟨x,hx⟩) ▸ (h ⟨x,hx⟩).property

private theorem twoCoordinateHyperplane {n : ℕ} (j : Fin n) (f : Vec k (n+1) →ₗ[k] k) (nf : f ≠ 0)
    (base : ∀ x, x j.castSucc = 0 → x (Fin.last n) = 0 → f x = 0) :
    (∀ x, f x = 0 ↔ x j.castSucc = 0) ∨
    ∃ t : k, ∀ x, f x = 0 ↔ x (Fin.last n) = t*x j.castSucc := by
  classical
  let ey : Vec k (n+1) := Pi.single j.castSucc 1
  let ez : Vec k (n+1) := Pi.single (Fin.last n) 1
  let a := f ey
  let b := f ez
  have expansion (x) : f x = x j.castSucc * a + x (Fin.last n) * b := by
    let u := x - x j.castSucc • ey - x (Fin.last n) • ez
    have zero := base u (by simp [u,ey,ez,j.castSucc_ne_last]) (by
      simp [u,ey,ez,Ne.symm j.castSucc_ne_last])
    change f (x - x j.castSucc • ey - x (Fin.last n) • ez) = 0 at zero
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at zero
    change _ = x j.castSucc * f ey + x (Fin.last n) * f ez
    linear_combination zero
  by_cases nb : b = 0
  · have na : a ≠ 0 := fun zero ↦ nf (LinearMap.ext fun x ↦ by simp [expansion x,nb,zero])
    exact Or.inl fun x ↦ by rw [expansion,nb,mul_zero,add_zero,mul_eq_zero]; simp [na]
  refine Or.inr ⟨-a/b,fun x ↦ ?_⟩
  rw [expansion]
  field_simp
  constructor <;> intro eq <;> linear_combination eq

/-- For one contained geometric six-space, at most 25 nonzero linear
forms in the original coordinates suffice, including the member at infinity.
Every smooth witness whose tangent contains the six-space satisfies the
tangent alternatives for every locus disjoint from these hyperplanes. -/
theorem sevenfoldPencil_exceptionalHyperplanes [CharZero k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k 9)) (rank : finrank k U = 7) (van : ∀ x ∈ U, eval x F = 0) :
    ∃ cuts : Finset (Module.Dual k (Vec k 9)), cuts.card ≤ 25 ∧ (∀ l ∈ cuts, l ≠ 0) ∧
      ∀ (p : Vec k 9) (O : Set (Vec k 9)), eval p F = 0 → gradientAt F p ≠ 0 →
        (∀ x ∈ U, dot x (gradientAt F p) = 0) → (∀ l ∈ cuts, ∀ x ∈ O, l x ≠ 0) →
        sevenfoldTangentCases F p O := by
  classical
  let j := Fin.last 7
  obtain ⟨E,base⟩ := sevenfoldPencil_coordinates U rank
  let G := linearPullback E.toLinearMap F
  have hG : G.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  obtain ⟨M,sym,deg,factor⟩ := cubic_coordinateResidualMatrix j G hG fun x hy hz ↦
    (eval_linearPullback _ _ _).trans (van _ ((base x).mpr ⟨hy,hz⟩))
  obtain ⟨bad,size,good⟩ := sevenfoldTangentCases_of_residualPencil j G M sym deg factor
  let y := (LinearMap.proj j.castSucc : Module.Dual k (Vec k 9)).comp E.symm.toLinearMap
  let z := (LinearMap.proj (Fin.last 8) : Module.Dual k (Vec k 9)).comp E.symm.toLinearMap
  let cut (t : k) := z - t • y
  let cuts := insert y (bad.image cut)
  have yval (x) : y (E x) = x j.castSucc := congrFun (E.symm_apply_apply x) _
  have zval (t) (x) : cut t (E x) = x (Fin.last 8) - t*x j.castSucc := by
    change E.symm (E x) _ - t * E.symm (E x) _ = _
    rw [E.symm_apply_apply]
  have size' : cuts.card ≤ 25 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans size) 1)
  refine ⟨cuts,size',?_,?_⟩
  · intro l hl zero
    rcases Finset.mem_insert.mp hl with rfl | ht
    · have eq := yval (Pi.single j.castSucc 1)
      rw [zero,LinearMap.zero_apply,Pi.single_eq_same] at eq
      exact zero_ne_one eq
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ht
      have eq := zval t (Pi.single (Fin.last 8) 1)
      rw [zero,LinearMap.zero_apply,Pi.single_eq_same,Pi.single_eq_of_ne j.castSucc_ne_last,mul_zero,sub_zero] at eq
      exact zero_ne_one eq
  intro q O onF smooth contains off
  obtain ⟨p,rfl⟩ := E.surjective q
  apply sevenfoldTangentCases_change E F p O
  let g := gradientAt F (E p)
  let f := (dotProductEquiv k (Fin 9) g).comp E.toLinearMap
  have fx (v) : f v = dot (E v) g := by
    change g ⬝ᵥ E v = E v ⬝ᵥ g
    exact dotProduct_comm ..
  have tan (v) : dot v (gradientAt G p) = f v :=
    (gradientPair_pullback E.toLinearMap F v p).trans (fx v).symm
  have nf : f ≠ 0 := by
    intro zero
    apply (dotProductEquiv k _).map_ne_zero_iff.mpr smooth
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := E.surjective x
    exact DFunLike.congr_fun zero v
  have avoidY (x) (hx : x ∈ E ⁻¹' O) : x j.castSucc ≠ 0 := (yval x) ▸ off y (Finset.mem_insert_self ..) (E x) hx
  rcases twoCoordinateHyperplane j f nf (fun x hy hz ↦ (fx x).trans
    (contains _ ((base x).mpr ⟨hy,hz⟩))) with inf | ⟨t,finite⟩
  · exact Or.inl fun x hx tx ↦ avoidY x hx ((inf x).mp ((tan x).symm.trans tx))
  have tangent (v) : dot v (gradientAt G p) = 0 ↔ v (Fin.last 8) = t*v j.castSucc := by rw [tan,finite]
  by_cases exception : t ∈ bad
  · apply Or.inl
    intro x hx tx
    apply off (cut t) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cut exception)) (E x) hx
    rw [zval,(tangent x).mp tx,sub_self]
  have tp : dot p (gradientAt G p) = 0 := by
    have hp : eval p G = 0 := (eval_linearPullback _ _ _).trans onF
    simpa only [map_sum,map_mul,eval_X,map_nsmul,hp,nsmul_zero,dot,gradientAt] using congrArg (eval p) hG.sum_X_mul_pderiv
  let w : Vec k 8 := p ∘ Fin.castSucc
  have rep : Fin.snoc w (t*w j) = p := by
    funext i
    cases i using Fin.lastCases with
    | last => exact (Fin.snoc_last ..).trans ((tangent p).mp tp).symm
    | cast i => exact Fin.snoc_castSucc (α := fun _ ↦ k) (t*w j) w i
  have regular := good t exception w (E ⁻¹' O)
  dsimp only at regular
  rw [rep] at regular
  exact regular tangent fun x hx _ ↦ avoidY x hx

/-- One bounded list works simultaneously for all contained six-spaces.
The budget precedes the algebraically closed field and the cubic. -/
theorem sevenfoldPencils_uniformCuts :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 9),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F → dimAtMost (singularCone F) 6 →
      ∃ cuts : Finset (Module.Dual k (Vec k 9)), cuts.card ≤ D ∧ (∀ l ∈ cuts, l ≠ 0) ∧
        ∀ (p : Vec k 9) (O : Set (Vec k 9)), eval p F = 0 → gradientAt F p ≠ 0 →
          (∃ U ∈ cubicCodimTwoSpaces (d := 6) F, ∀ x ∈ U, dot x (gradientAt F p) = 0) →
          (∀ l ∈ cuts, ∀ x ∈ O, l x ≠ 0) → sevenfoldTangentCases F p O := by
  classical
  obtain ⟨C,_,spaces⟩ := normalCubic_codimTwoSpaces
  refine ⟨⌈C⌉₊*25,?_⟩
  intro k _ _ _ F hom irr rk sing
  obtain ⟨finite,num⟩ := spaces k 6 F hom irr rk sing
  let S := finite.toFinset
  have budget : S.card ≤ ⌈C⌉₊ := (Set.ncard_eq_toFinset_card _ finite) ▸ Nat.cast_le.mp (num.trans (Nat.le_ceil C))
  have data (U : S) := finite.mem_toFinset.mp U.property
  choose cuts size nz cases using fun U : S ↦ sevenfoldPencil_exceptionalHyperplanes hom U.val (data U).1 (data U).2
  let allCuts := Finset.univ.biUnion cuts
  have inc (U : S) : cuts U ⊆ allCuts := fun _ hl ↦ Finset.mem_biUnion.mpr ⟨U,Finset.mem_univ _,hl⟩
  refine ⟨allCuts,Finset.card_biUnion_le.trans ?_,?_,?_⟩
  · calc
      ∑ U : S, (cuts U).card ≤ ∑ _ : S, 25 := Finset.sum_le_sum fun U _ ↦ size U
      _ = S.card*25 := by simp
      _ ≤ _ := Nat.mul_le_mul_right 25 budget
  · intro l hl
    obtain ⟨U,_,mem⟩ := Finset.mem_biUnion.mp hl
    exact nz U l mem
  · rintro p O onF smooth ⟨U,mem,contains⟩ off
    let u : S := ⟨U,finite.mem_toFinset.mpr mem⟩
    exact cases u p O onF smooth contains fun l hl ↦ off l (inc u hl)

end DimensionGrowth
