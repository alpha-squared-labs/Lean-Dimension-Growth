/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MatchQuadrics
public import DimensionGrowth.Sharp.CubicCut
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}

variable [Infinite k] {h : Vec k n} {F P Q B D : Poly k n} {S : Submodule k (Vec k n)}


structure FivePresentation (F : Poly k n) (h : Vec k n) (P Q : Poly k n) : Prop where
  fst : P.IsHomogeneous 3
  snd : Q.IsHomogeneous 2
  left : primeOn (flat h) P
  right : primeOn (flat h) Q
  factor : ∀ x ∈ flat h, eval x P * eval x Q = eval x F

theorem FivePresentation.scale (pr : FivePresentation F h P Q) {c : k} (nz : c ≠ 0) :
    FivePresentation F h (C c * P) (C c⁻¹ * Q) := by
  refine ⟨pr.fst.C_mul _,pr.snd.C_mul _,pr.left.scale nz,pr.right.scale (inv_ne_zero nz),?_⟩
  intro x hx
  rw [map_mul,eval_C,map_mul,eval_C,←pr.factor x hx]
  field_simp

theorem presentFive {G : Poly k (n+1)} {l : Vec k (n+1)}
    (hom : G.IsHomogeneous 5) (irr : Irreducible G) (ne : l ≠ 0)
    (out : ¬hasLineFactor G l) (bad : ¬integralAt G l) :
    ∃ P Q, FivePresentation G l P Q := by
  unfold integralAt at bad
  push Not at bad
  obtain ⟨L,inj,ran,red⟩ := bad
  have nz := nonzeroOn irr (by rw [hom.totalDegree irr.ne_zero];decide) ne ran
  obtain ⟨A,B,eq,ha,hb,ia,ib⟩ := quinticSplit (homogeneous_linearPullback L hom) nz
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

theorem alignThree (prime : Irreducible P) (lp : P.IsHomogeneous 3)
    (factor : P*Q=B*D) (nz : P*Q≠0) (lb : B.IsHomogeneous 3) (dvd : P ∣ B) :
    ∃ c : k, c ≠ 0 ∧ B=C c*P ∧ Q=C c*D := by
  have nb := left_ne_zero_of_mul (factor ▸ nz : B*D≠0)
  obtain ⟨J,e⟩ := dvd
  have nj := right_ne_zero_of_mul (e ▸ nb : P*J≠0)
  have deg := lb.totalDegree nb
  rw [e,totalDegree_mul_of_isDomain prime.ne_zero nj,lp.totalDegree prime.ne_zero] at deg
  obtain ⟨c,eq⟩ : ∃ c : k, J = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  refine ⟨c,fun z ↦ nj (by rw [eq,z,map_zero]),by rw [e,eq,mul_comm],?_⟩
  exact mul_left_cancel₀ prime.ne_zero (factor.trans (by rw [e,eq,mul_assoc]))

theorem fivePaired (hp : P.IsHomogeneous 3) (hb : B.IsHomogeneous 3) (hd : D.IsHomogeneous 2)
    (pr : primeOn S P) (vis : visible S Q)
    (eq : ∀ x ∈ S, eval x P * eval x Q = eval x B * eval x D) :
    relates S P Q B D := by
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
  have align {U V : Poly k n} (hu : U.IsHomogeneous 3)
      (fac : linearPullback L P * linearPullback L Q = linearPullback L U * linearPullback L V)
      (dvd : linearPullback L P ∣ linearPullback L U) : relates S P Q U V := by
    obtain ⟨c,hc,p,q⟩ := alignThree irr (homogeneous_linearPullback L hp) fac prod
      (homogeneous_linearPullback L hu) dvd
    refine ⟨c,hc,?_⟩
    intro x hx
    obtain ⟨v,rfl⟩ : x ∈ L.range := by rwa [ran]
    rw [←eval_linearPullback,←eval_linearPullback,←eval_linearPullback,←eval_linearPullback,p,q]
    simp
  rcases irr.prime.dvd_or_dvd (⟨_,same.symm⟩ :
    linearPullback L P ∣ linearPullback L B * linearPullback L D) with a|b
  · exact align hb same a
  have nd := right_ne_zero_of_mul (same ▸ prod : linearPullback L B * linearPullback L D ≠ 0)
  obtain ⟨J,e⟩ := b
  have nj := right_ne_zero_of_mul (e ▸ nd : linearPullback L P * J ≠ 0)
  have dg := (homogeneous_linearPullback L hd).totalDegree nd
  rw [e,totalDegree_mul_of_isDomain irr.ne_zero nj,
    (homogeneous_linearPullback L hp).totalDegree irr.ne_zero] at dg
  omega

theorem fiveMatching {l : Vec k n} (p : FivePresentation F h P Q) (q : FivePresentation F l B D)
    (pr : primeOn (flat h ⊓ flat l) P) (vis : visible (flat h ⊓ flat l) Q) :
    relates (flat h ⊓ flat l) P Q B D :=
  fivePaired p.fst q.fst q.snd pr vis (fun x hx ↦ (p.factor x hx.1).trans (q.factor x hx.2).symm)

theorem fiveAdjust {l : Vec k n} (q : FivePresentation F l B D)
    (hit : relates S P Q B D) :
    ∃ X Y, FivePresentation F l X Y ∧ aligned S P Q X Y ∧
      (scales (flat l) B D → scales (flat l) X Y) := by
  obtain ⟨c,hc,e⟩ := hit
  refine ⟨_,_,q.scale (inv_ne_zero hc),?_,?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := e x hx
    rw [map_mul,eval_C,map_mul,eval_C,inv_inv,u,v,inv_mul_cancel_left₀ hc]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,eq⟩
    refine ⟨a*c⁻¹*c⁻¹,?_⟩
    intro x hx
    rw [map_mul,eval_C,map_mul,eval_C,inv_inv,eq x hx]
    field_simp

theorem FivePresentation.overlap (p : FivePresentation F h P Q) (dim : 7 ≤ n)
    (ne : h ≠ 0) (esc : spread U g) :
    ∀ᶠ j in U, primeOn (flat h ⊓ flat (g j)) P ∧ visible (flat h ⊓ flat (g j)) Q :=
  (p.left.cutThree p.fst (flatLarge dim ne) esc).and
    (keepVisible esc ((by decide : 2 ≤ 6).trans (flatLarge dim ne)) p.right.visible)

end DimensionGrowth.SharpTest
