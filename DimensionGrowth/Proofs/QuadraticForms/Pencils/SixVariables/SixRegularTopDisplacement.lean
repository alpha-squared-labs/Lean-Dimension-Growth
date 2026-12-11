/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopQuadrics
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroShift
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! On every fixed normal displacement the polar in a direction (a,t)
has the quadratic part M(t) in the six tangential displacement coordinates. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]

private theorem polarOnTangentAxis (P : Pencil k 6) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (a d : Vec k 6) (t : Vec k 2) : eval (Fin.append d (0:Vec k 2)) (polar F (Fin.append a t))=
      quad (P.matrix t) d := by
  let h := Fin.append d (0:Vec k 2)
  let z := Fin.append (0:Vec k 6) t
  have plus : h+z=Fin.append d t := by funext j; cases j using Fin.addCases (m:=6) (n:=2) <;> simp [h,z]
  have minus : h-z=Fin.append d (-t) := by funext j; cases j using Fin.addCases (m:=6) (n:=2) <;> simp [h,z]
  have odd : eval (-t) P.C= -eval t P.C := by simpa [pow_succ] using P.cubic.eval_smul (-1:k) t
  have even (i) : eval (-t) (P.b i)=eval t (P.b i) := by simpa using (P.bquad i).eval_smul (-1:k) t
  have zero (i) : eval (0:Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
  have negM : P.matrix (-t)= -P.matrix t := by simp [Pencil.matrix,neg_smul,add_comm]
  have qneg : quad (P.matrix (-t)) d= -quad (P.matrix t) d := by simp [quad,dot,negM,neg_mulVec]
  have frontH : front (n:=2) h=d := funext (fun i ↦ Fin.append_left ..)
  have backH : back (m:=6) h=0 := funext (fun i ↦ Fin.append_right ..)
  have vanish := ZeroCentre.tangentGradient P hom model h
  dsimp only at vanish
  rw [frontH,backH] at vanish
  have v0 : front (n:=2) (gradientAt F h)=0 := by
    rw [show (fun i ↦ eval (0:Vec k 2) (P.b i))=0 from funext zero] at vanish
    simpa [Pencil.matrix] using vanish
  have dotEq (c : Vec k 6) : dot (Fin.append c t) (gradientAt F h)=dot (back (m:=6) (gradientAt F h)) t := by
    rw [show dot (Fin.append c t) (gradientAt F h)=dot (gradientAt F h) (Fin.append c t) from dotProduct_comm ..,
      dot_append (s:=6) (b:=2),v0,show dot (0:Vec k 6) c=0 from zero_dotProduct _,zero_add]
  rw [eval_polar_eq_dot_gradient]
  change dot (Fin.append a t) (gradientAt F h)=_
  rw [dotEq]
  have test := MovingEightPair.cubic_direction_difference hom h z
  rw [plus,minus,model,model,qneg,odd] at test
  have atZ : eval z F=eval t P.C := by rw [show z=Fin.append 0 t from rfl,model]; simp [quad,dot]
  rw [atZ,show dot z (gradientAt F h)=dot (back (m:=6) (gradientAt F h)) t from dotEq 0] at test
  simp only [even] at test
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -test

/-- The full affine correction on a fibre exists also when M(p) is
singular, for arbitrary tangent and normal parts of the polar direction. -/
theorem displacementPolar_fibre (P : Pencil k 6) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (a : Vec k 6) (t p : Vec k 2) : ∃ L : Poly k 6,L.totalDegree≤1 ∧ ∀ d,
      eval (Fin.append d p) (polar F (Fin.append a t))=quad (P.matrix t) d+eval d L := by
  let Q := polar F (Fin.append a t)
  obtain ⟨H,sym,_,form⟩ := quadric_gradient (cubicPolar_homogeneous hom (Fin.append a t))
  let y := Fin.append (0:Vec k 6) p
  let coeff := front (n:=2) (H *ᵥ y)
  let L := linForm coeff + C (eval y Q)
  have deg : (linForm coeff).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  refine ⟨L,(totalDegree_add ..).trans (max_le deg.totalDegree_le (by simp)),?_⟩
  intro d
  let x := Fin.append d (0:Vec k 2)
  have append : x+y=Fin.append d p := by funext j; cases j using Fin.addCases (m:=6) (n:=2) <;> simp [x,y]
  have xy : dot x (H *ᵥ y)=dot coeff d := by
    rw [show dot x (H *ᵥ y)=dot (H *ᵥ y) (Fin.append d (0:Vec k 2)) from dotProduct_comm ..,
      dot_append (s:=6) (b:=2),show dot (back (m:=6) (n:=2) (H *ᵥ y)) 0=0 from dotProduct_zero _,add_zero]
  have expand := Pencil.quad_expand H sym x y 1
  simp only [one_smul,one_pow,one_mul,mul_one,append,xy,form] at expand
  change eval (Fin.append d p) Q=quad (P.matrix t) d+eval d L
  have ll : eval d L=dot coeff d+eval y Q := by simp [L,linForm,dot]
  rw [ll]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  change 2*eval (Fin.append d p) Q=2*eval x Q+2*dot coeff d+2*eval y Q at expand
  rw [show eval x Q=quad (P.matrix t) d from polarOnTangentAxis P hom model a d t] at expand
  linear_combination expand

/-- Two independent regular normal components impose two conditions on
the eight original shifts. The bound holds for every choice of the
tangent components of both polar directions. -/
theorem displacementPolars_dimension [IsAlgClosed k] (P : Pencil k 6) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (rank : P.minRank 3) (t u : Vec k 2) (dt : (P.matrix t).det≠0) (du : (P.matrix u).det≠0)
    (ind : t 0*u 1-t 1*u 0≠0) (a b : Vec k 6) :
    dimAtMost {h : Vec k 8 | eval h (polar F (Fin.append a t))=0 ∧ eval h (polar F (Fin.append b u))=0} 6 := by
  let Q := polar F (Fin.append a t)
  let R := polar F (Fin.append b u)
  let V : Chart k 8 := ⟨[Q,R],[]⟩
  have test (z) : z∈V.carrier ↔ eval z Q=0 ∧ eval z R=0 := by simp [V,Chart.carrier]
  change dimAtMost {h : Vec k 8 | eval h Q=0 ∧ eval h R=0} 6
  rw [show {h : Vec k 8 | eval h Q=0 ∧ eval h R=0}=V.carrier from Set.ext (fun z ↦ (test z).symm)]
  obtain ⟨bnd,cb⟩ := V.exists_bound
  apply incidence_dimension_over_tail (m:=6) (n:=2) V.carrier ⟨_,Chart.complexity_carrier cb⟩ Set.univ
    (d:=2) (e:=4) (dimAtMost_of_affineDim_le _ (affineDim_univ 2).le) (fun _ _ ↦ Set.mem_univ _)
  intro p
  obtain ⟨L,dl,ll⟩ := displacementPolar_fibre P hom model a t p
  obtain ⟨M,dm,mm⟩ := displacementPolar_fibre P hom model b u p
  apply dimAtMost_subset _ (regularPencil_topIntersections P rank t u dt du ind L M dl dm).2
  intro d h
  exact ⟨(ll d).symm.trans ((test _).mp h).1,(mm d).symm.trans ((test _).mp h).2⟩

end DimensionGrowth.SixRegular
