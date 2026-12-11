/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.TernaryReducedPolarCut
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinarySectionModel
import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioTransversePlane
import Mathlib.Combinatorics.Nullstellensatz

/-! Ground transverse pencil sections for reduced plane cubics, including
cubics with rational singularities and reducible cubics. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

private theorem finitePencilCentre {G : Poly k 3} (hom : G.IsHomogeneous 3)
    (nz : G≠0) (size : 4<Fintype.card k) : ∃ w : Vec k 2,eval (cubicPencilCentre w) G≠0 := by
  by_contra! all
  have prod : G*X 2=0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ fun _ ↦ Finset.univ
    · intro i
      have bound := (hom.mul (isHomogeneous_X k (2:Fin 3))).totalDegree_le
      exact ((degreeOf_le_totalDegree _ _).trans bound).trans_lt (by simpa using size)
    intro x _
    rw [map_mul,eval_X]
    by_cases z : x 2=0
    · simp [z]
    let w : Vec k 2 := ![x 0/x 2,x 1/x 2]
    have eq : x = x 2 • cubicPencilCentre w := by
      funext i
      fin_cases i <;> simp [w,cubicPencilCentre,z,div_eq_inv_mul]
    have zero : eval x G=0 := by
      conv_lhs => rw [eq,hom.eval_smul,all w,mul_zero]
    rw [zero,zero_mul]
  exact (mul_ne_zero nz (X_ne_zero (2:Fin 3))) prod

private theorem finitePencilLine {G : Poly k 3} (hom : G.IsHomogeneous 3)
    (sq : Squarefree G) (large : 3<ringChar k) (size : 6<Fintype.card k) :
    ∃ (w : Vec k 2) (t : k),eval (cubicPencilCentre w) G≠0 ∧
      ∀ x : Vec k 2, x≠0 → eval (cubicPencilMap w t x) G=0 →
        eval (cubicPencilMap w t x) (polar G (cubicPencilCentre w))≠0 := by
  obtain ⟨w,out⟩ := finitePencilCentre hom sq.ne_zero (by omega)
  let u := cubicPencilCentre w
  let S := hypersurface G ∩ hypersurface (polar G u)
  let slope (p : Point k 3) := (p.rep 1-w 1*p.rep 2)/(p.rep 0-w 0*p.rep 2)
  have cap : (slope '' S).ncard≤6 := (Set.ncard_image_le (Set.toFinite S)).trans (ternaryReduced_polarPoints hom sq large u out)
  have missingSlope : ∃ t : k,t ∉ slope '' S := by
    by_contra! covers
    have eq : slope '' S=Set.univ := Set.eq_univ_of_forall covers
    rw [eq,Set.ncard_univ,Nat.card_eq_fintype_card] at cap
    omega
  obtain ⟨t,omitSlope⟩ := missingSlope
  refine ⟨w,t,out,?_⟩
  intro x nx hit tangent
  let y := cubicPencilMap w t x
  have nb : x 1 ≠ 0 := by
    intro zero
    have eq : y = x 0 • u := by funext i; fin_cases i <;> simp [y,cubicPencilMap,u,cubicPencilCentre,zero,mul_comm]
    change eval y G = 0 at hit
    rw [eq,hom.eval_smul] at hit
    have z := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ((mul_eq_zero.mp hit).resolve_right out)
    apply nx; funext i; fin_cases i <;> assumption
  have ny : y ≠ 0 := by
    intro z
    have xx : x 0 = 0 := congrFun z 2
    have b := congrFun z 0
    exact nb (by simpa [y,cubicPencilMap,xx] using b)
  let p := Projectivization.mk k y ny
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep k y ny
  change (s:k) • y = p.rep at rep
  have on : p ∈ S := by
    change eval p.rep G = 0 ∧ eval p.rep (polar G u) = 0
    rw [← rep,hom.eval_smul,(cubicPolar_homogeneous hom u).eval_smul]
    exact ⟨mul_eq_zero_of_right _ hit,mul_eq_zero_of_right _ tangent⟩
  apply omitSlope ⟨p,on,?_⟩
  dsimp only [slope]
  rw [← rep]
  simp only [Pi.smul_apply,smul_eq_mul]
  change ((s:k)*(w 1*x 0+t*x 1)-w 1*((s:k)*x 0)) / ((s:k)*(w 0*x 0+x 1)-w 0*((s:k)*x 0)) = t
  rw [show (s:k)*(w 0*x 0+x 1)-w 0*((s:k)*x 0) = (s:k)*x 1 by ring,div_eq_iff (mul_ne_zero s.ne_zero nb)]
  ring

/-- Both coefficients of the pencil and its complementary coordinate
belong to the ground field; the section stays smooth after base change. -/
theorem ternaryReduced_transversePlane [NeZero (2:k)] [NeZero (3:k)] {G : Poly k 3}
    (hom : G.IsHomogeneous 3) (sq : Squarefree (geometric G)) (large : 3<ringChar k)
    (size : 6<Fintype.card k) : ∃ (w : Vec k 2) (t : k),
      let Q := linearPullback (cubicPencilMap w t) G
      Q≠0 ∧ singularCone (geometric Q) ⊆ {0} := by
  obtain ⟨w,t,out,lin⟩ := finitePencilLine hom (mvSquarefree_of_map _ sq) large size
  let J := cubicPencilMap w t
  let Q := linearPullback J G
  let e : Vec k 2 := ![1,0]
  have col : J e=cubicPencilCentre w := by funext i;fin_cases i <;> simp [J,e,cubicPencilMap,cubicPencilCentre]
  have value : eval e Q≠0 := by rw [show Q=_ from rfl,eval_linearPullback,col];exact out
  refine ⟨w,t,(show Q≠0 from fun z ↦ value (z ▸ map_zero _)),binaryCubic_smoothExt Q (homogeneous_linearPullback _ hom) ?_⟩
  intro x hx
  by_contra nx
  change x≠0 at nx
  apply lin x nx ((eval_linearPullback J x G).symm.trans hx.1)
  rw [←col,←eval_linearPullback,←polar_linearPullback]
  change eval x (polar Q e)=0
  simp [polar,smul_eq_C_mul,show ∀ i,eval x (pderiv i Q)=0 from hx.2]

end DimensionGrowth
