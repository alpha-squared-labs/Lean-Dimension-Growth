/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The signed determinant and the two actual linear frequencies left by
tangent integration in the count for large regular binary pencils, with both translated endpoint
masks. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- In every rank the dependence of the nonsingular tangent integral on
the regular member is exactly its determinant character. -/
theorem regularGauss_det (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k m) (sym : A.IsSymm) (unit : A.det≠0) :
    (∑ x : Vec k m,ψ (quad A x))=(quadraticChar k A.det:ℂ)*(∑ z : k,ψ (z^2))^m := by
  obtain ⟨w,_,⟨u,nu,det⟩,diag⟩ := quadraticGauss_diagonal ψ odd A sym
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  have prod_ne : ∏ i,w i≠0 := det ▸ mul_ne_zero (pow_ne_zero _ nu) unit
  have nz (i) : w i≠0 := (prod_ne_zero_iff.mp prod_ne) i (mem_univ i)
  have factor (i) : (∑ z : k,ψ (w i*z^2))=χ (w i)*(∑ z : k,ψ (z^2)) := by
    change _=(quadraticChar k (w i):ℂ)*_
    simpa only [mul_one,one_mul] using squareGauss_scaling ψ nt odd (w i) 1 (nz i) one_ne_zero
  have sq : χ u^2=1 := by change (quadraticChar k u:ℂ)^2=1; exact_mod_cast quadraticChar_sq_one nu
  have disc : ∏ i,χ (w i)=χ A.det := by rw [←map_prod χ,det,map_mul,map_pow,sq,one_mul]
  rw [show (∑ x : Vec k m,ψ (quad A x))=∏ i,∑ z : k,ψ (w i*z^2) by simpa using diag 1]
  simp_rw [factor]
  rw [prod_mul_distrib,disc,prod_const,card_univ,Fintype.card_fin]
  rfl

/-- Completion in all tangent coordinates keeps the unscaled plane
frequency outside the rational part of the phase. -/
theorem regularTangent_plane [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) {F : Poly k (m+2)} (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) {σ : k} (ns : σ≠0) {t : Vec k 2}
        (reg : regularMember P t)
    (v : Vec k m) (l : Vec k 2) :
    rayTangentSum ψ F t σ 1 v l =
      ((quadraticChar k σ:ℂ)^m*(∑ z : k,ψ (z^2))^m)*
      ((quadraticChar k (P.matrix t).det:ℂ)*ψ (σ*pencilPhase P (σ⁻¹ • v) 0 t+dot l t)) := by
  let A := P.matrix t
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let b : Vec k m := fun i ↦ eval t (P.b i)
  let y := b+σ⁻¹ • v
  let u := A⁻¹ *ᵥ y
  have linear : A *ᵥ u=y := by rw [show u=A⁻¹ *ᵥ y from rfl,mulVec_mulVec,A.mul_nonsing_inv
    (isUnit_iff_ne_zero.mpr reg),one_mulVec]
  have pairing (x : Vec k m) : dot u (A *ᵥ x)=dot y x :=
    sym.dotProduct_mulVec_comm.trans ((congrArg (x ⬝ᵥ ·) linear).trans (dotProduct_comm x y))
  have dual : quad A u=quad A⁻¹ y := by change u ⬝ᵥ A *ᵥ u=y ⬝ᵥ u; rw [linear,dotProduct_comm]
  let d := σ*pencilPhase P (σ⁻¹ • v) 0 t+dot l t
  have shift (x : Vec k m) : σ*eval (Fin.append x t) F+dot v x+dot l t=σ*quad A
    ((2:k)⁻¹ • u+x)+d := by
    rw [model,quad_expand A sym,dual,pairing]
    change σ*(quad A x+b ⬝ᵥ x+eval t P.C)+v ⬝ᵥ x+l ⬝ᵥ t=σ*(_+2*2⁻¹*((b+σ⁻¹ • v) ⬝ᵥ x)+_)+
      (σ*(eval t P.C+0 ⬝ᵥ t-(4:k)⁻¹*quad A⁻¹ y)+l ⬝ᵥ t)
    rw [zero_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rw [show (4:k)=2*2 by ring]
    field_simp [ns,NeZero.ne (2:k)]
    <;> ring
  have rank : A.rank=m := by simpa using A.rank_of_det_ne_zero reg
  calc
    _ = (∑ x : Vec k m,ψ (σ*quad A ((2:k)⁻¹ • u+x)))*ψ d := by
      simp only [rayTangentSum,one_smul,shift,AddChar.map_add_eq_mul,sum_mul]
    _ = (∑ x : Vec k m,ψ (σ*quad A x))*ψ d :=
      congrArg (·*_) (Equiv.sum_comp (Equiv.addLeft ((2:k)⁻¹ • u)) (fun x : Vec k m ↦
      ψ (σ*quad A x)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nt odd A sym σ ns,rank,regularGauss_det ψ nt
      odd A sym reg]; dsimp only [A,d]; ring

/-- The two-endpoint term at a fixed nonopposite pair, after the exact
Gauss integration. The remaining two-dimensional sum has both original
endpoint tests, the determinant sign and the actual translated frequencies. -/
theorem regularCentre_fixedPair_plane [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
  (odd : ringChar k≠2)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m)
      (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) (h w : Vec k (m+2)) (a b : k) (den : a+b≠0) :
    let r := b/(a+b)
    let u := (a+b)*r*(1-r)
    let f := w+u • gradientAt F h
    let S := {x | regularMember P (back (m:=m) (n:=2) x)}
    phaseSum ψ {x | appendMask S h x ∧ regularMember P (back (x+r • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ψ (u*(1-2*r)*eval h F-r*dot w h)*((quadraticChar k (a+b):ℂ)^m*(∑ z : k,ψ (z^2))^m)*
      ∑ t : Vec k 2,if regularMember P t ∧ rayEndpointPair P (back (m:=m) h) r t then
        (quadraticChar k (P.matrix t).det:ℂ)*ψ
          ((a+b)*pencilPhase P ((a+b)⁻¹ • front (n:=2) f) 0 t+dot (back (m:=m) f) t) else 0 := by
  intro r u f S
  rw [regularCentre_fixedPair ψ hom P h w a b den]
  let c := ψ (u*(1-2*r)*eval h F-r*dot w h)
  let G := (quadraticChar k (a+b):ℂ)^m*(∑ z : k,ψ (z^2))^m
  change c*_=c*G*_
  rw [mul_assoc c G]
  apply congrArg (c*·)
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs with on
  · exact regularTangent_plane ψ nt odd P model den on.1 _ _
  · simp

end DimensionGrowth.Pencil
