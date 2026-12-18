/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PrimeSections
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}

variable [Infinite k] {h : Vec k n} {F P Q B D : Poly k n} {S : Submodule k (Vec k n)}


structure Presentation (F : Poly k n) (h : Vec k n) (P Q : Poly k n) : Prop where
  fst : P.IsHomogeneous 2
  snd : Q.IsHomogeneous 2
  left : primeOn (flat h) P
  right : primeOn (flat h) Q
  factor : ∀ x ∈ flat h, eval x P * eval x Q = eval x F

theorem Presentation.swap (pr : Presentation F h P Q) : Presentation F h Q P :=
  ⟨pr.snd,pr.fst,pr.right,pr.left,fun x hx ↦ (mul_comm ..).trans (pr.factor x hx)⟩

theorem primeOn.scale (pr : primeOn S P) {c : k} (nz : c ≠ 0) : primeOn S (C c * P) := by
  obtain ⟨r,L,inj,ran,irr⟩ := pr
  refine ⟨r,L,inj,ran,?_⟩
  have e : linearPullback L (C c * P) = C c * linearPullback L P := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,map_mul,eval_C,map_mul,eval_C,eval_linearPullback]
  rw [e]
  exact (irreducible_isUnit_mul (nz.isUnit.map C)).mpr irr

theorem Presentation.scale (pr : Presentation F h P Q) {c : k} (nz : c ≠ 0) :
    Presentation F h (C c * P) (C c⁻¹ * Q) := by
  refine ⟨pr.fst.C_mul _,pr.snd.C_mul _,pr.left.scale nz,pr.right.scale (inv_ne_zero nz),?_⟩
  intro x hx
  rw [map_mul,eval_C,map_mul,eval_C,←pr.factor x hx]
  field_simp

theorem presentationOfSplit {G : Poly k (n+1)} {l : Vec k (n+1)}
    (hom : G.IsHomogeneous 4) (irr : Irreducible G) (ne : l ≠ 0)
    (out : ¬hasLineFactor G l) (bad : ¬integralAt G l) :
    ∃ P Q, Presentation G l P Q := by
  unfold integralAt at bad
  push Not at bad
  obtain ⟨L,inj,ran,red⟩ := bad
  have nz := nonzeroOn irr (by rw [hom.totalDegree irr.ne_zero];decide) ne ran
  obtain ⟨A,B,eq,ha,hb,ia,ib⟩ := quarticSplit (homogeneous_linearPullback L hom) nz
    (noLinearOn ne out inj ran) red
  obtain ⟨R,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have id (x) : R (L x) = x := DFunLike.congr_fun inv x
  have pull (T : Poly k n) : linearPullback L (linearPullback R T) = T := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,eval_linearPullback,id]
  refine ⟨linearPullback R A,linearPullback R B,homogeneous_linearPullback _ ha,
    homogeneous_linearPullback _ hb,⟨n,L,inj,ran,by rwa [pull]⟩,⟨n,L,inj,ran,by rwa [pull]⟩,?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ : x ∈ L.range := by rwa [ran]
  rw [eval_linearPullback,eval_linearPullback,id,←map_mul,←eq,eval_linearPullback]

def relates (S : Submodule k (Vec k n)) (P Q B D : Poly k n) :=
  ∃ c : k, c ≠ 0 ∧ ∀ x ∈ S, eval x B = c * eval x P ∧ eval x Q = c * eval x D

theorem alignFactors (prime : Irreducible P) (lp : P.IsHomogeneous 2)
    (factor : P*Q=B*D) (nz : P*Q≠0) (lb : B.IsHomogeneous 2) (dvd : P ∣ B) :
    ∃ c : k, c ≠ 0 ∧ B=C c*P ∧ Q=C c*D := by
  have nb := left_ne_zero_of_mul (factor ▸ nz : B*D≠0)
  obtain ⟨J,e⟩ := dvd
  have nj := right_ne_zero_of_mul (e ▸ nb : P*J≠0)
  have deg := lb.totalDegree nb
  rw [e,totalDegree_mul_of_isDomain prime.ne_zero nj,lp.totalDegree prime.ne_zero] at deg
  obtain ⟨c,eq⟩ : ∃ c : k, J = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  refine ⟨c,fun z ↦ nj (by rw [eq,z,map_zero]),by rw [e,eq,mul_comm],?_⟩
  exact mul_left_cancel₀ prime.ne_zero (factor.trans (by rw [e,eq,mul_assoc]))

theorem paired (hp : P.IsHomogeneous 2) (hb : B.IsHomogeneous 2) (hd : D.IsHomogeneous 2)
    (pr : primeOn S P) (vis : visible S Q)
    (eq : ∀ x ∈ S, eval x P * eval x Q = eval x B * eval x D) :
    relates S P Q B D ∨ relates S P Q D B := by
  obtain ⟨r,L,inj,ran,irr⟩ := pr
  have mem (x) : L x ∈ S := ran ▸ (show L x ∈ L.range from ⟨x,rfl⟩)
  obtain ⟨z,hz,hit⟩ := vis
  obtain ⟨y,rfl⟩ : z ∈ L.range := by rwa [ran]
  have nq : linearPullback L Q ≠ 0 := fun e ↦ hit (by rw [←eval_linearPullback,e,map_zero])
  have prod := mul_ne_zero irr.ne_zero nq
  have same : linearPullback L P * linearPullback L Q = linearPullback L B * linearPullback L D := by
    apply MvPolynomial.funext
    intro v
    simp only [map_mul,eval_linearPullback]
    exact eq _ (mem v)
  have align {U V : Poly k n} (hu : U.IsHomogeneous 2)
      (fac : linearPullback L P * linearPullback L Q = linearPullback L U * linearPullback L V)
      (dvd : linearPullback L P ∣ linearPullback L U) : relates S P Q U V := by
    obtain ⟨c,hc,p,q⟩ := alignFactors irr (homogeneous_linearPullback L hp) fac prod
      (homogeneous_linearPullback L hu) dvd
    refine ⟨c,hc,?_⟩
    intro x hx
    obtain ⟨v,rfl⟩ : x ∈ L.range := by rwa [ran]
    rw [←eval_linearPullback,←eval_linearPullback,←eval_linearPullback,←eval_linearPullback,p,q]
    simp
  rcases irr.prime.dvd_or_dvd (⟨_,same.symm⟩ :
    linearPullback L P ∣ linearPullback L B * linearPullback L D) with a|b
  · exact Or.inl (align hb same a)
  · exact Or.inr (align hd (same.trans (mul_comm ..)) b)

end DimensionGrowth.SharpTest

