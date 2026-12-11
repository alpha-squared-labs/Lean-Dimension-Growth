/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveJoint
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalAugmentedMinor
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence

/-! The finite-field all-directions intersection is used on the original
grid. Its scalar extension is contained in both geometric direction
spaces, so their shift bounds apply over the algebraic closure. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] {N d e : ℕ}

/-- Two independent ground directions on a principal open of controlled
degree, obtained using homogeneous polynomial interpolation. -/
theorem independentOnFiniteOpen [Fintype k] (D : Poly k 2) (hom : D.IsHomogeneous d) (nd : D≠0)
    (size : d+1≤Fintype.card k) :
    ∃ p q : Vec k 2,eval p D≠0 ∧ eval q D≠0 ∧ p 0*q 1-p 1*q 0≠0 := by
  have pick (L : Poly k 2) (hl : L.IsHomogeneous 1) (nz : L≠0) : ∃ t : Vec k 2,eval t D≠0 ∧ eval t L≠0 := by
    by_contra! none
    apply mul_ne_zero nd nz
    apply (hom.mul hl).eq_zero_of_forall_eval_eq_zero_of_le_card
    · intro t;rw [map_mul];by_cases z : eval t D=0
      · simp [z]
      · simp [none t z]
    · simpa using size
  obtain ⟨p,hp,p0⟩ := pick (X 0) (isHomogeneous_X k _) (X_ne_zero _)
  rw [eval_X] at p0
  let L : Poly k 2 := C (p 0)*X 1-C (p 1)*X 0
  have nz : L≠0 := fun z ↦ p0 (by have t := congrArg (eval (![0,1]:Vec k 2)) z;simpa [L] using t)
  obtain ⟨q,hq,det⟩ := pick L ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)) nz
  exact ⟨p,q,hp,hq,by simpa [L] using det⟩

theorem baseSpace_rayFrequency (P : Pencil k N) (q : Vec k 2) :
    let ι := algebraMap k (Alg k)
    baseSpace (rayFrequencySpace P q)=rayFrequencySpace (P.mapCoefficients ι) (extendVec ι q) := by
  intro ι
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  let E := P.mapCoefficients ι
  let t := extendVec ι q
  have forms : (fun i ↦ eval t (E.b i))=ι ∘ b := funext fun i ↦ (MvPolynomial.map_eval ι q (P.b i)).symm
  change baseSpace (A.mulVecLin.range⊔k ∙ b)= (E.matrix t).mulVecLin.range⊔(Alg k) ∙ _
  rw [←appendColumn_range,←appendColumn_range,forms,matrix_map_direction,←appendColumn_map,
    range_mulVecLin,range_mulVecLin,baseSpace_span_frame]
  rfl

theorem curveFreeGrid (N : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
    3≤Fintype.card k → ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (keep : Vec k 2 → Prop) (p q : Vec k 2),keep p → keep q → p 0*q 1-p 1*q 0≠0 →
    ∀ e : ℕ,(∀ t,keep t → e+finrank k (rayFrequencySpace P t)≤N) →
    let V := curveFrequencySpace P keep
    ∃ S : Set (Vec (Alg k) ((N+2)+(N+2))),complexity S b ∧ codimAtLeast S (N-finrank k V+min e 2) ∧
      ∀ z : Vec k ((N+2)+(N+2)),front (n:=2) (gradientAt F (front (n:=N+2) z))∈V →
        front (m:=N) (n:=2) (back (m:=N+2) z)∈V → geomGrid S z := by
  obtain ⟨b,cx⟩ := curveFreeJoint_complexity N
  refine ⟨b,?_⟩
  intro k _ _ _ _ card P F hom full model keep p q hp hq apart e cap V
  let ι := algebraMap k (Alg k)
  let E := P.mapCoefficients ι
  let V' := baseSpace V
  let p' := extendVec ι p
  let q' := extendVec ι q
  let L (t : Vec (Alg k) 2) := ∃ s : Vec k 2,keep s ∧ t=extendVec ι s
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  have extSplit := P.splitModel_baseChange card hom (fun z ↦ by
    simpa only [show Fin.append (front (n:=2) z) (back (m:=N) z)=z from Fin.append_castAdd_natAdd] using model (front (n:=2) z) (back (m:=N) z)) ι
  have split (x : Vec (Alg k) N) (s : Vec (Alg k) 2) := extSplit (Fin.append x s)
  have head (x : Vec (Alg k) N) (s : Vec (Alg k) 2) : front (n:=2) (Fin.append x s)=x := funext (Fin.append_left x s)
  have tail (x : Vec (Alg k) N) (s : Vec (Alg k) 2) : back (m:=N) (Fin.append x s)=s := funext (Fin.append_right x s)
  simp only [head,tail] at split
  let D := splitEndpointCoordinates (Alg k) N 2
  have frame : E.hasModel (geometric F) := ⟨D.toLinearMap,D.surjective,fun x ↦ by
    have eq := split (D x).1 (D x).2
    change eval (D.symm (D x)) (geometric F)=_ at eq
    rwa [D.symm_apply_apply] at eq⟩
  have active := commonRadical_output E frame ((effective_baseChange F).trans full)
  have cap' (t) (on : L t) : e+finrank (Alg k) (rayFrequencySpace E t)≤N := by
    obtain ⟨s,on,rfl⟩ := on
    rw [←baseSpace_rayFrequency,baseSpace_finrank];exact cap s on
  have sub : V'≤curveFrequencySpace E L := by
    apply le_iInf
    rintro ⟨t,s,on,rfl⟩
    rw [←baseSpace_rayFrequency]
    apply span_mono
    exact Set.image_mono (iInf_le (fun q : {t // keep t} ↦ (rayFrequencySpace P q.val)) ⟨s,on⟩)
  have apart' : p' 0*q' 1-p' 1*q' 0≠0 := (show _=ι (p 0*q 1-p 1*q 0) by rw [map_sub,map_mul,map_mul]) ▸ (map_ne_zero ι).mpr apart
  have cod := curveFreeJoint_codimension (hom.map ι) E split active L p' q' ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ apart' cap' V' sub
  refine ⟨curveFreeJoint (geometric F) V',cx _ _ _ (hom.map ι),by change codimAtLeast (curveFreeJoint (MvPolynomial.map ι F) V') _;rw [←baseSpace_finrank V];exact cod,?_⟩
  intro z h w
  have grad (x : Vec k (N+2)) : gradientAt (geometric F) (extendVec ι x)=extendVec ι (gradientAt F x) := by
    funext i;change eval (extendVec ι x) (pderiv i (MvPolynomial.map ι F))=ι (eval x (pderiv i F))
    rw [pderiv_map,MvPolynomial.map_eval];rfl
  change front (n:=2) (gradientAt (geometric F) (extendVec ι (front (n:=N+2) z)))∈V' ∧
    extendVec ι (front (n:=2) (back (m:=N+2) z))∈V'
  rw [grad]
  exact ⟨subset_span ⟨_,h,rfl⟩,subset_span ⟨_,w,rfl⟩⟩

end DimensionGrowth.MovingRadical
