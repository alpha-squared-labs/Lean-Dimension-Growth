/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowComparison
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! For a centre outside the conic plane the projected ternary equation
is the Chow polynomial evaluated on lines through that centre. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

def conicCentre (c : Vec k 3) : Vec k 4 := Fin.cons 1 c

def conicCentreMatrix (c : Vec ℤ 3) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of fun i ↦ Fin.cons (-c i) (Pi.single i 1)

def conicCentreMap (c : Vec k 3) : Vec k 4 →ₗ[k] Vec k 3 :=
  LinearMap.pi fun i ↦ LinearMap.proj i.succ - c i • LinearMap.proj 0

theorem conicCentreMatrix_value (c : Vec ℤ 3) (z : Vec k 4) :
    intMap (conicCentreMatrix c) z = conicCentreMap (fun i ↦ (c i : k)) z := by
  funext i
  change (∑ j, ((conicCentreMatrix c i j : ℤ) : k) * z j) = z i.succ - (c i:k)*z 0
  rw [Fin.sum_univ_succ]
  simp [conicCentreMatrix,Pi.single_apply,ite_mul,sub_eq_add_neg,add_comm]

private def zeroHead : Vec k 3 →ₗ[k] Vec k 4 where
  toFun := fun x ↦ Fin.cons (α := fun _ : Fin 4 ↦ k) 0 x
  map_add' u v := by funext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rfl
  map_smul' a u := by funext i; refine Fin.cases (by simp) (fun j ↦ ?_) i; rfl

/-- Inverse to projection on the plane, including its relation to the
intersection vector obtained by Plücker contraction. -/
theorem conicCentre_frame (y : Vec k 4) (c : Vec k 3) (outside : dot y (conicCentre c) ≠ 0) :
    ∃ J : Vec k 3 →ₗ[k] Vec k 4, Function.Injective J ∧
      LinearMap.range J = LinearMap.ker (dotProductEquiv k _ y) ∧
      (∀ x, conicCentreMap c (J x) = x) ∧
      ∀ x : Vec k 3, dot y (conicCentre c) • J x =
        dot y (conicCentre c) • Fin.cons 0 x - dot y (Fin.cons 0 x) • conicCentre c := by
  let m := dotProductEquiv k (Fin 4) y
  let e := conicCentre c
  let s := zeroHead (k := k)
  let A := conicCentreMap c
  let J := s - (m.comp s).smulRight ((m e)⁻¹ • e)
  have n : m e ≠ 0 := outside
  have val (x) : J x = s x - (m (s x) * (m e)⁻¹) • e := by simp [J,smul_smul]
  have inside (x) : m (J x) = 0 := by rw [val,map_sub,map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ n,mul_one,sub_self]
  have Ae : A e = 0 := by funext i; change c i - c i * 1 = 0; simp
  have As (x : Vec k 3) : A (s x) = x := by funext i; change x i - c i * 0 = x i; simp
  have recover (x) : A (J x) = x := by rw [val,map_sub,map_smul,Ae,smul_zero,sub_zero,As]
  have inj : Function.Injective J := fun a b h ↦ (recover a).symm.trans ((congrArg A h).trans (recover b))
  have nm : m ≠ 0 := fun h ↦ n (by rw [h]; rfl)
  have rank : finrank k (LinearMap.ker m) + 1 = 4 := by
    simpa only [finrank_fin_fun] using Module.Dual.finrank_ker_add_one_of_ne_zero nm
  have eq : LinearMap.range J = LinearMap.ker m := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨x,rfl⟩; exact inside x)
    (by rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun]; exact Nat.le_of_succ_le_succ rank.le)
  refine ⟨J,inj,eq,recover,fun x ↦ ?_⟩
  change m e • J x = m e • s x - m (s x) • e
  rw [val,smul_sub,smul_smul,show m e*(m (s x)*(m e)⁻¹) = m (s x) by field_simp]

def centreTestMatrix (c : Vec k 3) : Matrix (Fin 6) (Fin 3) k :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![-c 1,c 0,0], ![-c 2,0,c 0], ![0,-c 2,c 1]]

def conicChowSlice (c : Vec k 3) (Ψ : Poly k 6) : Poly k 3 :=
  linearPullback (centreTestMatrix c).mulVecLin Ψ

theorem conicChowSlice_value (c : Vec k 3) (Ψ : Poly k 6) (x : Vec k 3) :
    eval x (conicChowSlice c Ψ) = eval (pluckerSix (conicCentre c) (Fin.cons 0 x)) Ψ := by
  rw [conicChowSlice,eval_linearPullback,Matrix.mulVecLin_apply]
  apply congrArg (fun u : Vec k 6 ↦ eval u Ψ)
  have coords (a : k) (u : Vec k 3) : Fin.cons (α := fun _ : Fin 4 ↦ k) a u = ![a,u 0,u 1,u 2] := by
    funext j; fin_cases j <;> rfl
  rw [conicCentre,coords,coords]
  funext i
  fin_cases i <;> simp [centreTestMatrix,pluckerSix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem conicChowSlice_map {E : Type} [Field E] (ι : k →+* E) (c : Vec k 3) (Ψ : Poly k 6) :
    MvPolynomial.map ι (conicChowSlice c Ψ) = conicChowSlice (ι ∘ c) (MvPolynomial.map ι Ψ) := by
  have mat : (centreTestMatrix c).map ι = centreTestMatrix (ι ∘ c) := by
    ext i j
    change ι (centreTestMatrix c i j) = centreTestMatrix (ι ∘ c) i j
    fin_cases i <;> fin_cases j <;> simp [centreTestMatrix]
  rw [conicChowSlice,linearPullback_baseChange,Matrix.toMatrix'_mulVecLin,mat]; rfl

/-- Subtracting the first coordinate times the centre gives an affine
direction representing the same bivector. -/
theorem conicCentre_directions (c : Vec k 3) (w : Vec k 4) :
    ∃ x : Vec k 3, pluckerSix (conicCentre c) w =
      pluckerSix (conicCentre c) (Fin.cons 0 x) := by
  let e := conicCentre c
  let d := w - w 0 • e
  have eq : Fin.cons (α := fun _ : Fin 4 ↦ k) 0 (Fin.tail d) = d := by
    funext i
    refine Fin.cases ?_ (fun j ↦ rfl) i
    change 0 = w 0 - w 0 * 1
    simp
  refine ⟨Fin.tail d,?_⟩
  rw [eq]
  change pluckerSlice e w = pluckerSlice e (w - w 0 • e)
  rw [map_sub,map_smul,pluckerSlice_apply e e,pluckerSix_self,smul_zero,sub_zero]

/-- The base locus of all the tests through an affine centre is exactly
the conic. This includes centres on its plane. -/
theorem conicChowSlice_zero_iff [CharZero k] (y : Vec k 4) (Q : Poly k 4) (ny : y ≠ 0)
    (hom : Q.IsHomogeneous 2) (Ψ : Poly k 6)
    (chow : chowConic (K := k) {z | dot (algebraMap k (Alg k) ∘ y) z = 0 ∧
      eval z (geometric Q) = 0} Ψ)
    (proper : ∃ z : Vec (Alg k) 4, dot (algebraMap k (Alg k) ∘ y) z = 0 ∧ eval z (geometric Q) ≠ 0)
    (c : Vec (Alg k) 3) :
    conicChowSlice c (geometric Ψ) = 0 ↔
      dot (algebraMap k (Alg k) ∘ y) (conicCentre c) = 0 ∧ eval (conicCentre c) (geometric Q) = 0 := by
  let ι := algebraMap k (Alg k)
  let m := dotProductEquiv (Alg k) (Fin 4) (ι ∘ y)
  let e := conicCentre c
  have hQ : (geometric Q).IsHomogeneous 2 := hom.map ι
  have test (w : Vec (Alg k) 4) : eval (pluckerSix e w) (geometric Ψ) = 0 ↔
      eval (m e • w - m w • e) (geometric Q) = 0 := chowConic_contraction_zero_iff y Q hom Ψ chow e w
  constructor
  · intro h
    have van (w : Vec (Alg k) 4) : eval (m e • w - m w • e) (geometric Q) = 0 := by
      obtain ⟨z,eq⟩ := conicCentre_directions c w
      apply (test w).mp
      rw [show e = conicCentre c from rfl,eq,← conicChowSlice_value,h,map_zero]
    have inside : m e = 0 := by
      by_contra ne
      obtain ⟨z,hz,nz⟩ := proper
      have h := van z
      rw [show m z = 0 from hz,zero_smul,sub_zero,hQ.eval_smul] at h
      exact mul_ne_zero (pow_ne_zero _ ne) nz h
    have nm : m ≠ 0 := (dotProductEquiv _ _).map_ne_zero_iff.mpr fun h ↦ ny (funext fun i ↦
      ι.injective ((congrFun h i).trans ι.map_zero.symm))
    obtain ⟨w,one⟩ := (LinearMap.surjective_iff_ne_zero.mpr nm) 1
    have h := van w
    rw [inside,one,zero_smul,one_smul,zero_sub,← neg_one_smul (Alg k),hQ.eval_smul] at h
    exact ⟨inside,by simpa using h⟩
  · rintro ⟨plane,on⟩
    apply MvPolynomial.funext
    intro z
    rw [map_zero,conicChowSlice_value]
    apply (test _).mpr
    rw [show m e = 0 from plane,zero_smul,zero_sub,← neg_smul,hQ.eval_smul,on,mul_zero]

/-- Over the algebraic closure the slice is a nonzero scalar times the
quadratic in the inverse frame. Hence it is geometrically irreducible. -/
theorem conicChowSlice_geometry [CharZero k] (S : Set (Vec (Alg k) 4)) (y : Vec k 4) (Q : Poly k 4)
    (ny : y ≠ 0) (hom : Q.IsHomogeneous 2)
    (locus : S = {z | dot (algebraMap k (Alg k) ∘ y) z = 0 ∧ eval z (geometric Q) = 0})
    (regular : ∀ z ∈ S, z ≠ 0 → LinearIndependent (Alg k) ![algebraMap k (Alg k) ∘ y,gradientAt (geometric Q) z])
    (Ψ : Poly k 6) (chow : chowConic S Ψ) (c : Vec ℤ 3)
    (outside : dot (algebraMap k (Alg k) ∘ y) (conicCentre (fun i ↦ (c i : Alg k))) ≠ 0) :
    let A := intMap (k := Alg k) (conicCentreMatrix c)
    let q := conicChowSlice (fun i ↦ (c i : k)) Ψ
    geoForm 2 q ∧ Set.InjOn A (Submodule.span (Alg k) S : Set _) ∧
      A '' S = {z | eval z (geometric q) = 0} := by
  let ι := algebraMap k (Alg k)
  let m := ι ∘ y
  let v := fun i ↦ (c i : Alg k)
  let e := conicCentre v
  let A := conicCentreMap v
  let q := conicChowSlice (fun i ↦ (c i : k)) Ψ
  let E := Alg k
  have n : m ≠ 0 := fun h ↦ ny (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  obtain ⟨J,ij,frame,left,inter⟩ := conicCentre_frame m v outside
  have plane (z : Vec E 4) (hz : z ∈ S) : dot m z = 0 := (locus ▸ hz).1
  have linear : Submodule.span E S ≤ LinearMap.range J := by rw [frame,Submodule.span_le]; exact plane
  have irr := smoothPlaneConic_frame_irreducible m n (geometric Q) (hom.map ι)
    (fun z hy hq ↦ regular z (locus ▸ ⟨hy,hq⟩)) J ij frame
  have zeros := chowConic_contraction_zero_iff y Q hom Ψ (locus ▸ chow)
  obtain ⟨b,nb,vals⟩ := planeQuadric_tests_proportional m n (geometric Q) (hom.map ι)
    (geometric Ψ) (chow.1.map ι) J frame irr zeros
  let a := b*(dot m e)^2
  have na : a ≠ 0 := mul_ne_zero nb (pow_ne_zero 2 outside)
  have changeK : geometric q = conicChowSlice v (geometric Ψ) := by
    change MvPolynomial.map ι (conicChowSlice _ Ψ) = _
    rw [conicChowSlice_map]
    congr 1
  have hQ : (geometric Q).IsHomogeneous 2 := hom.map ι
  have value (x : Vec E 3) : eval x (geometric q) = a * eval (J x) (geometric Q) := by
    rw [changeK,conicChowSlice_value,vals,← inter,hQ.eval_smul]
    exact (mul_assoc ..).symm
  have factor : geometric q = C a * linearPullback J (geometric Q) := MvPolynomial.funext fun x ↦ by
    rw [value,map_mul,eval_C,eval_linearPullback]
  have mat : intMap (k := E) (conicCentreMatrix c) = A := funext (conicCentreMatrix_value c)
  refine ⟨⟨homogeneous_linearPullback _ chow.1,?_,⟩,?_,?_⟩
  · rw [factor]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr na).map C)).mpr irr
  · rw [mat]
    intro x hx z hz eq
    obtain ⟨p,rfl⟩ := linear hx
    obtain ⟨r,rfl⟩ := linear hz
    exact congrArg J ((left p).symm.trans (eq.trans (left r)))
  · rw [mat]
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := linear (Submodule.subset_span hz)
      change eval (A (J x)) (geometric q) = 0
      rw [show A (J x) = x from left x,value,(show eval (J x) (geometric Q) = 0 from (locus ▸ hz).2),mul_zero]
    · intro x hx
      have z : eval (J x) (geometric Q) = 0 := (mul_eq_zero.mp ((value x).symm.trans hx)).resolve_left na
      exact ⟨J x,locus ▸ ⟨frame.le ⟨x,rfl⟩,z⟩,left x⟩

end DimensionGrowth
