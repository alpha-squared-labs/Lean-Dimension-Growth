/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DivisorLimit
public import DimensionGrowth.Sharp.PrimeSections
public import DimensionGrowth.Sharp.PureSplit
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}




theorem irreducibleThree {F : Poly k n} (hom : F.IsHomogeneous 3) (nz : F ≠ 0)
    (nl : noLin F) : Irreducible F := by
  by_contra fail
  obtain ⟨a,b,P,Q,ha,hb,eq,hp,hq,fac⟩ := splitPure hom nz (by decide) fail
  have := higherFactor nl nz hp ha ⟨Q,fac⟩
  have := higherFactor nl nz hq hb ⟨P,fac.trans (mul_comm ..)⟩
  omega

theorem quinticSplit {F : Poly k n} (hom : F.IsHomogeneous 5) (nz : F ≠ 0)
    (nl : noLin F) (red : ¬Irreducible F) :
    ∃ P Q : Poly k n, F=P*Q ∧ P.IsHomogeneous 3 ∧ Q.IsHomogeneous 2 ∧ Irreducible P ∧ Irreducible Q := by
  obtain ⟨a,b,P,Q,ha,hb,eq,hp,hq,fac⟩ := splitPure hom nz (by decide) red
  have p : P ∣ F := ⟨Q,fac⟩
  have q : Q ∣ F := ⟨P,fac.trans (mul_comm ..)⟩
  have := higherFactor nl nz hp ha p
  have := higherFactor nl nz hq hb q

  rcases (show (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨P,Q,fac,hp,hq,irreducibleThree hp (ne_zero_of_dvd_ne_zero nz p)
      (fun u hu dvd ↦ nl u hu (dvd.trans p)),irreducibleQuad hq (ne_zero_of_dvd_ne_zero nz q)
      (fun u hu dvd ↦ nl u hu (dvd.trans q))⟩
  · exact ⟨Q,P,fac.trans (mul_comm ..),hq,hp,irreducibleThree hq (ne_zero_of_dvd_ne_zero nz q)
      (fun u hu dvd ↦ nl u hu (dvd.trans q)),irreducibleQuad hp (ne_zero_of_dvd_ne_zero nz p)
      (fun u hu dvd ↦ nl u hu (dvd.trans p))⟩

variable [Infinite k]

theorem cubicCut {G : Poly k n} (hom : G.IsHomogeneous 3) (irr : Irreducible G)
    (size : 6 ≤ n) (esc : spread U g) : ∀ᶠ i in U, primeOn (flat (g i)) G := by
  have deg := hom.totalDegree irr.ne_zero
  have out := noDivisor irr (by omega) (by omega) esc
  filter_upwards [out,esc.nonzero (by omega)] with i good ne
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨L,inj,ran,_,_⟩ := restrictRows ne
    exact ⟨_,L,inj,ran,irreducibleThree (homogeneous_linearPullback L hom)
      (nonzeroOn irr (by omega) ne ran) (noLinearOn ne good inj ran)⟩

theorem primeOn.cutThree {S : Submodule k (Vec k n)} {P : Poly k n} (pr : primeOn S P)
    (hom : P.IsHomogeneous 3) (big : 6 ≤ finrank k S) (esc : spread U g) :
    ∀ᶠ i in U, primeOn (S ⊓ flat (g i)) P := by
  obtain ⟨m,L,inj,ran,irr⟩ := pr
  have e := (LinearEquiv.ofInjective L inj).finrank_eq
  rw [ran,finrank_fin_fun] at e
  have step := cubicCut (homogeneous_linearPullback L hom) irr (by omega) (esc.pull inj)
  filter_upwards [step] with i hit
  obtain ⟨r,T,ti,tr,ir⟩ := hit
  refine ⟨r,L.comp T,inj.comp ti,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      have hy : dualRows L (g i) ⬝ᵥ T y=0 := by
        have mem : T y ∈ T.range := ⟨y,rfl⟩
        rw [tr] at mem
        exact mem
      exact ⟨ran ▸ (show L (T y) ∈ L.range from ⟨_,rfl⟩),(dualDot L (g i) (T y)).symm.trans hy⟩
    · rintro ⟨a,b⟩
      obtain ⟨v,rfl⟩ : x ∈ L.range := by rwa [ran]
      obtain ⟨w,rfl⟩ : v ∈ T.range := by rw [tr];exact (dualDot ..).trans b
      exact ⟨w,rfl⟩
  · have eq : linearPullback (L.comp T) P = linearPullback T (linearPullback L P) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,eval_linearPullback,eval_linearPullback]
      rfl
    rwa [eq]

end DimensionGrowth.SharpTest
