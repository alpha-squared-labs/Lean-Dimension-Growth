/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceTestLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A bounded pencil of lines for the plane cubic at infinity in the ruled affine cubic estimate.
Projection from u outside the cubic has at most six points on its polar. Seven integer slopes
therefore include a transverse line. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def cubicPencilCentre (a : Vec k 2) : Vec k 3 := ![a 0,a 1,1]

/-- The two columns are the centre u and the direction (1,t,0). -/
def cubicPencilMap (a : Vec k 2) (t : k) : Vec k 2 →ₗ[k] Vec k 3 where
  toFun x := ![a 0*x 0+x 1,a 1*x 0+t*x 1,x 0]
  map_add' x y := by funext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp [mul_add] <;> ring

private theorem outsideChartCentre [CharZero k] {G : Poly k 3} (hom : G.IsHomogeneous 3) (ng : G ≠ 0) :
    ∃ a : Fin 2 → Fin 4, eval (cubicPencilCentre (fun i ↦ ((a i).val:k))) G ≠ 0 := by
  let f := freezeTrailing (m := 2) (1 : Vec k 1) G
  have val (x : Vec k 2) : eval x f = eval (Fin.snoc x 1) G := by
    rw [show f = _ from rfl,eval_freezeTrailing,Fin.append_right_eq_snoc]; rfl
  have nz : f ≠ 0 := by
    intro zero
    apply ng
    apply homogeneous_ext_affineChart (n := 2) hom (isHomogeneous_zero (Fin 3) k 3)
    intro x
    rw [← val,zero,map_zero,map_zero]
  obtain ⟨a,h⟩ := boundedPolynomialValue (n := 2) (d := 3) f nz
    (cubicSlice_leading (m := 2) (s := 1) G hom (1 : Vec k 1)).1
  refine ⟨a,?_⟩
  rw [val] at h
  have eq : Fin.snoc (fun i ↦ ((a i).val:k)) 1 = cubicPencilCentre (fun i ↦ ((a i).val:k)) := by
    funext i; fin_cases i <;> rfl
  rwa [← eq]

/-- Each smooth point of tangency and each singular point on a pencil
line is a zero of the polar in the fixed centre. The bound of six counts
their distinct projective points over the geometric field. -/
theorem cubicPencil_polarPoints [CharZero k] {G : Poly k 3}
    (hom : G.IsHomogeneous 3) (irr : Irreducible G) {u : Vec k 3} (outside : eval u G ≠ 0) :
    let S := hypersurface G ∩ hypersurface (polar G u)
    S.Finite ∧ S.ncard ≤ 6 := by
  let Q := polar G u
  have value : eval u Q = 3*eval u G := by
    simpa only [Q,polar,smul_eq_C_mul,map_sum,map_mul,eval_C,eval_X,nsmul_eq_mul,map_ofNat,Nat.cast_ofNat]
      using congrArg (eval u) hom.sum_X_mul_pderiv
  have nq : Q ≠ 0 := fun eq ↦ (mul_ne_zero (by norm_num) outside) (value.symm.trans (eq ▸ map_zero _))
  have proper : Q ∉ Ideal.span {G} := by
    intro member
    have le := (totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp member) nq).trans
      (cubicPolar_homogeneous hom u).totalDegree_le
    rw [hom.totalDegree irr.ne_zero] at le; omega
  have cut := curve_proper_form_cut (Ideal.span {G}) (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) Q (cubicPolar_homogeneous hom u) (by decide) proper
  rwa [idealPoints_span_form] at cut

private theorem chooseSlope [CharZero k] (a : Vec k 2) (S : Set (Point k 3)) (fin : S.Finite) (size : S.ncard ≤ 6) :
    ∃ j : Fin 7, ∀ p ∈ S, (p.rep 1-a 1*p.rep 2)/(p.rep 0-a 0*p.rep 2) ≠ (j.val:k) := by
  let slope (p : Point k 3) := (p.rep 1-a 1*p.rep 2)/(p.rep 0-a 0*p.rep 2)
  let embed (i : Fin 7) := (i.val:k)
  have inj : Function.Injective embed := fun i j h ↦ Fin.ext (Nat.cast_injective (R := k) h)
  by_contra! bad
  have sub : Set.range embed ⊆ slope '' S := by rintro _ ⟨i,rfl⟩; exact bad i
  have le := (Set.ncard_le_ncard sub (fin.image slope)).trans ((Set.ncard_image_le fin).trans size)
  rw [Set.ncard_range_of_injective inj,Nat.card_fin] at le
  omega

/-- For every integral ternary cubic, one of the 4×4 integral centres
and seven slopes works over the entire field. Applying this over the
algebraic closure gives the test in every geometric direction. -/
theorem cubicPencil_transverseLine [CharZero k] (G : Poly k 3) (hom : G.IsHomogeneous 3) (irr : Irreducible G) :
    ∃ (a : Fin 2 → Fin 4) (j : Fin 7), let w := fun i ↦ ((a i).val:k)
      let u := cubicPencilCentre w
      eval u G ≠ 0 ∧ ∀ x : Vec k 2, x ≠ 0 → eval (cubicPencilMap w (j.val:k) x) G = 0 →
        eval (cubicPencilMap w (j.val:k) x) (polar G u) ≠ 0 := by
  obtain ⟨a,out⟩ := outsideChartCentre hom irr.ne_zero
  let w (i) := ((a i).val:k)
  let u := cubicPencilCentre w
  let S := hypersurface G ∩ hypersurface (polar G u)
  obtain ⟨fin,size⟩ := cubicPencil_polarPoints hom irr out
  obtain ⟨j,omitSlope⟩ := chooseSlope w S fin size
  refine ⟨a,j,out,?_⟩
  intro x nx hit tangent
  let t := (j.val:k)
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
  apply omitSlope p on
  change _ = t
  rw [← rep]
  simp only [Pi.smul_apply,smul_eq_mul]
  change ((s:k)*(w 1*x 0+t*x 1)-w 1*((s:k)*x 0)) / ((s:k)*(w 0*x 0+x 1)-w 0*((s:k)*x 0)) = t
  rw [show (s:k)*(w 0*x 0+x 1)-w 0*((s:k)*x 0) = (s:k)*x 1 by ring,div_eq_iff (mul_ne_zero s.ne_zero nb)]
  ring

end DimensionGrowth
