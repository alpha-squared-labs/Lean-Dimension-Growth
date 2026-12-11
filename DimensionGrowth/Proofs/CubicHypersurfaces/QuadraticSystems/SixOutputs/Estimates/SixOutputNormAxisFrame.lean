/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquarePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! At a common ternary zero the vanishing mixed quadrics are absorbed in
the five free coordinates, keeping the original binary form over its field. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem normAxis_coordinates (f : Vec k 3 →ₗ[k] k) (nf : f≠0)
    (b : Vec k 3) (nb : b≠0) (hb : f b=0) :
    ∃ S : Vec k 3 ≃ₗ[k] Vec k 3, S b=![0,0,1] ∧ ∀ x,(S x) 0=f x := by
  obtain ⟨u,hu⟩ := (LinearMap.surjective_iff_ne_zero.mpr nf) 1
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at dim
  let B := (finBasisOfFinrankEq k f.ker (show finrank k f.ker=2 by omega)).equivFun
  let bv : f.ker := ⟨b,hb⟩
  have nz : B bv≠0 := B.map_ne_zero_iff.mpr (fun h ↦ nb (congrArg Subtype.val h))
  let t : Vec k 2 := ![0,1]
  let U := LinearEquiv.toSpanNonzeroSingleton k _ (B bv) nz
  let V := LinearEquiv.toSpanNonzeroSingleton k _ t (fun h ↦ one_ne_zero (congrFun h 1))
  obtain ⟨A,extend⟩ := Submodule.exists_linearEquiv_restrict_eq (U.symm.trans V)
  have eq : ((V 1).val : Vec k 2)=A (U 1).val := by
    simpa only [LinearEquiv.trans_apply,U.symm_apply_apply] using extend (U 1)
  have axis : A (B bv)=t := by simpa [U,V] using eq.symm
  let P := (LinearMap.id - f.smulRight u).codRestrict f.ker (fun x ↦
    show f (x-f x • u)=0 by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self])
  let W := (B.trans A).toLinearMap.comp P
  let L := LinearMap.pi ![f,(LinearMap.proj 0).comp W,(LinearMap.proj 1).comp W]
  have inj : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun x h ↦ by
    have h₀ : f x=0 := congrFun h 0
    have rest : W x=0 := funext fun i ↦ by
      fin_cases i
      · exact congrFun h 1
      · exact congrFun h 2
    have px : P x=0 := (B.trans A).map_eq_zero_iff.mp rest
    have zero : x-f x • u=0 := congrArg Subtype.val px
    simpa [h₀] using zero
  let S := LinearEquiv.ofBijective L ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  have pbase : P b=bv := Subtype.ext (show b-f b • u=b by simp [hb])
  have rest : W b=![0,1] := (congrArg (B.trans A) pbase).trans axis
  refine ⟨S,funext fun i ↦ ?_,fun _ ↦ rfl⟩
  fin_cases i
  · exact hb
  · exact congrFun rest 0
  · exact congrFun rest 1

private theorem normAxis_outputs (M : NormalForms k 3 5) (b : Vec k 3) (nb : b≠0)
    (on : M.mapValue b=0) (S : Vec k 3 ≃ₗ[k] Vec k 3) (axis : S b=![0,0,1]) :
    ∃ T : Vec k 5 ≃ₗ[k] Vec k 5,∀ x,T (M.mapValue x)=ternarySquareCentreMap (S x) := by
  let Q := ternarySquareCentreNormalForms k
  let φ := linearPullback S.toLinearMap
  have inj : Function.Injective φ := pullbackEquiv_injective S
  let G : NormalForms k 3 5 := ⟨φ ∘ Q.outputs,fun i ↦ homogeneous_linearPullback _ (Q.quadratic i),
    Q.independent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj),0,isHomogeneous_zero _ _ _⟩
  have gval (x : Vec k 3) : G.mapValue x=ternarySquareCentreMap (S x) := by
    refine (funext (fun i ↦ eval_linearPullback S.toLinearMap x (Q.outputs i))).trans (ternarySquareCentreNormalForms_value _)
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre M
  obtain ⟨J,_,surj,_,_,read⟩ := fiveTernary_projectionCentre G
  have nSq : sixTernarySquare b≠0 := by
    intro z
    apply nb
    funext i
    fin_cases i
    · exact (mul_self_eq_zero.mp (congrFun z 0))
    · exact (mul_self_eq_zero.mp (congrFun z 3))
    · exact (mul_self_eq_zero.mp (congrFun z 5))
  have centre : k ∙ sixTernarySquare b=L.ker := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show L (sixTernarySquare b)=0 from (values _).trans on))
    (by rw [ker,finrank_span_singleton nc,finrank_span_singleton nSq])
  have van : J (sixTernarySquare b)=0 := by rw [read,gval,axis]; ext i;fin_cases i <;> simp [ternarySquareCentreMap]
  have sub : L.ker≤J.ker := by rwa [←centre,Submodule.span_singleton_le_iff_mem]
  let U := L.liftOfSurjective onto ⟨J,sub⟩
  have desc (b : Vec k 6) : U (L b)=J b := LinearMap.equivOfSurjective_apply onto sub
  have surU : Function.Surjective U := by
    intro y
    obtain ⟨b,eq⟩ := surj y
    exact ⟨L b,(desc b).trans eq⟩
  refine ⟨LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr surU,surU⟩,fun x ↦ ?_⟩
  change U (M.mapValue x)=_
  rw [←values,desc,read,gval]

private theorem normAxis_quadric (P : Poly k 3) (hom : P.IsHomogeneous 2)
    (van : eval ![0,0,1] P=0) : ∃ c : Vec k 5,∀ x,eval x P=dot c (ternarySquareCentreMap x) := by
  let Q := squareNormalForms k
  let t := (sixQuadricsEquiv Q).symm ⟨P,hom⟩
  have val (x : Vec k 3) : eval x P=dot t (sixTernarySquare x) := by
    have h := combination_eval Q t x
    rw [show sixQuadricsEquiv Q t=⟨P,hom⟩ from (sixQuadricsEquiv Q).apply_symm_apply _] at h
    exact h.trans (congrArg (dot t) (funext (square_eval x)))
  have last := (val ![0,0,1]).symm.trans van
  simp [dot,sixTernarySquare,Fin.sum_univ_succ] at last
  refine ⟨![t 0,t 1,t 3,t 2,t 4],fun x ↦ ?_⟩
  rw [val]
  simp [dot,sixTernarySquare,ternarySquareCentreMap,Fin.sum_univ_succ,last]
  ring

/-- Over the original field, an adapted ternary frame and a linear shear
of the five free variables retain the binary quadratic form and the
deleted locus. The residual scalar is allowed to vanish. -/
theorem sixOutput_normAxis_frame [NeZero (3:k)] (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : SixPolarBinaryModel k)
    (active : M.factor≠0) (b : Vec k 3) (nb : b≠0) (on : M.ternary.mapValue b=0)
    (factorZero : M.factor b=0) (mixedZero : M.linearTerm b=0)
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (κ : k),
      (∀ a w x,eval (E.symm (a,Fin.append w x)) F=
        dot a (ternarySquareCentreMap x)+x 0*quad M.matrix w+κ*(x 2)^3) ∧
      ∀ y,ternarySquareCentreMap (back (m:=2) (E y).2)=0 ↔ M.ternary.mapValue (back (m:=2) (e y).2)=0 := by
  obtain ⟨S,axis,first⟩ := normAxis_coordinates M.factor active b nb factorZero
  obtain ⟨T,outputs⟩ := normAxis_outputs M.ternary b nb on S axis
  have sb : S.symm ![0,0,1]=b := S.symm_apply_eq.mpr axis.symm
  have mixed (i : Fin 2) : ∃ c : Vec k 5,∀ x,M.linearTerm (S.symm x) i=dot c (ternarySquareCentreMap x) := by
    let P := linearPullback S.symm.toLinearMap (M.mixed i)
    have zero : eval ![0,0,1] P=0 := by
      rw [show eval ![0,0,1] P=eval (S.symm ![0,0,1]) (M.mixed i) from eval_linearPullback ..,sb]
      exact congrFun mixedZero i
    obtain ⟨c,h⟩ := normAxis_quadric P (homogeneous_linearPullback _ (M.homogeneous i)) zero
    exact ⟨c,fun x ↦ (eval_linearPullback S.symm.toLinearMap x (M.mixed i)).symm.trans (h x)⟩
  choose c mix using mixed
  let C := Fintype.linearCombination k c
  have absorb (w x) : dot (M.linearTerm (S.symm x)) w=dot (C w) (ternarySquareCentreMap x) := by
    change _=(∑ i,w i • c i) ⬝ᵥ _
    rw [sum_dotProduct]
    simp only [smul_dotProduct,smul_eq_mul]
    change (∑ i,M.linearTerm (S.symm x) i*w i)=∑ i,w i*dot (c i) (ternarySquareCentreMap x)
    simp_rw [mix]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm .. 
  obtain ⟨J,κ,cubic⟩ := fiveTernary_squareCentre_residualShear
    (linearPullback S.symm.toLinearMap M.ternary.residual) (homogeneous_linearPullback _ M.ternary.cubic)
  let D := rankTwoDualFrame T
  let space := Vec k 5 × (Vec k 2 × Vec k 3)
  let B : space ≃ₗ[k] space := {
    toFun := fun q ↦ (D q.1+C q.2.1+J (S q.2.2),q.2.1,S q.2.2)
    invFun := fun q ↦ (D.symm (q.1-J q.2.2-C q.2.1),q.2.1,S.symm q.2.2)
    left_inv := by rintro ⟨a,w,x⟩;simp
    right_inv := by rintro ⟨a,w,x⟩;simp
    map_add' := by
      rintro ⟨a,w,x⟩ ⟨d,h,v⟩
      change (D (a+d)+C (w+h)+J (S (x+v)),w+h,S (x+v))=
        ((D a+C w+J (S x))+(D d+C h+J (S v)),w+h,S x+S v)
      simp only [map_add]
      abel_nf
    map_smul' := by
      rintro t ⟨a,w,x⟩
      change (D (t • a)+C (t • w)+J (S (t • x)),t • w,S (t • x))=
        (t • (D a+C w+J (S x)),t • w,t • S x)
      simp only [map_smul,smul_add] }
  let split := (LinearEquiv.refl k (Vec k 5)).prodCongr (splitEndpointCoordinates k 2 3)
  let E := ((e.trans split).trans B).trans split.symm
  have read (a : Vec k 5) (w : Vec k 2) (x : Vec k 3) : split (a,Fin.append w x)=(a,w,x) :=
    Prod.ext rfl (Prod.ext (funext (Fin.append_left w x)) (funext (Fin.append_right w x)))
  have tail (w : Vec k 2) (x : Vec k 3) : back (Fin.append w x)=x := funext (Fin.append_right w x)
  refine ⟨E,κ,?_,?_⟩
  · intro a w x
    change eval (e.symm (split.symm (B.symm (split (a,Fin.append w x))))) F=_
    rw [read]
    let d := a-J x-C w
    change eval (e.symm (D.symm d,Fin.append w (S.symm x))) F=_
    have out := outputs (S.symm x)
    rw [S.apply_symm_apply] at out
    have dotEq : dot (D.symm d) (M.ternary.mapValue (S.symm x))=dot d (ternarySquareCentreMap x) := by
      rw [←out,←rankTwoDualFrame_pair T (D.symm d) (M.ternary.mapValue (S.symm x))]
      exact (congrArg (fun v ↦ dot v (T (M.ternary.mapValue (S.symm x)))) (D.apply_symm_apply d))
    have f := first (S.symm x)
    rw [S.apply_symm_apply] at f
    have g := cubic x
    simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap] at g
    rw [form,dotEq,SixPolarBinaryModel.tailValue,←f,absorb,g]
    change (a-J x-C w) ⬝ᵥ _+_ = _
    rw [sub_dotProduct,sub_dotProduct]
    simp only [dot,dotProduct]
    ring
  · intro y
    change ternarySquareCentreMap (back (m:=2) (split.symm (B (split (e y)))).2)=0 ↔ _
    generalize e y=q
    obtain ⟨a,z⟩ := q
    change ternarySquareCentreMap (back (m:=2) (Fin.append (front z) (S (back z))))=0 ↔ _
    rw [tail,←outputs,T.map_eq_zero_iff]

end DimensionGrowth
