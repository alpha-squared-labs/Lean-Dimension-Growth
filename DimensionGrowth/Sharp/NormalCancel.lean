/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

def kills (S : Submodule k (Vec k n)) (v : Vec k n) := ∀ a ∈ S, a ⬝ᵥ v = 0

theorem separate {a : Vec k n} {S : Submodule k (Vec k n)} (ha : a ∉ S) :
    ∃ v : Vec k n, kills S v ∧ a ⬝ᵥ v ≠ 0 := by
  obtain ⟨f,nz,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  obtain ⟨v,rfl⟩ := (dotProductEquiv k _).surjective f
  refine ⟨v,?_,by rw [dotProduct_comm];exact nz⟩
  intro b hb
  rw [dotProduct_comm]
  have mem : dotProductEquiv k _ v b ∈ S.map (dotProductEquiv k _ v) := ⟨b,hb,rfl⟩
  rwa [z,Submodule.mem_bot] at mem

theorem evLin (a x : Vec k n) : eval x (linForm a) = a ⬝ᵥ x := by simp [linForm,dotProduct]

theorem linNz {a : Vec k n} (ne : a ≠ 0) : linForm a ≠ 0 := by
  obtain ⟨x,_,nz⟩ := separate (S:=⊥) (a:=a) (by simpa)
  intro eq
  exact nz (by rw [←evLin,eq,map_zero])

theorem linDeg {a : Vec k n} (ne : a ≠ 0) : (linForm a).totalDegree = 1 := by
  have hom : (linForm a).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  exact hom.totalDegree (linNz ne)

theorem cancelLinear [Infinite k] {S : Submodule k (Vec k n)} {a : Vec k n} {G : Poly k n}
    (out : a ∉ S) (van : ∀ x, kills S x → a ⬝ᵥ x * eval x G = 0) :
    ∀ x, kills S x → eval x G = 0 := by
  intro x hx
  obtain ⟨y,hy,nz⟩ := separate out
  let L : Vec k 2 →ₗ[k] Vec k n :=
    { toFun := fun z ↦ z 0 • x + z 1 • y
      map_add' := by intro z w; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intro r z; simp [smul_add,smul_smul] }
  have eq : linearPullback L (linForm a) * linearPullback L G = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero,eval_linearPullback,eval_linearPullback,evLin]
    apply van
    intro b hb
    change b ⬝ᵥ (z 0 • x + z 1 • y) = 0
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hx b hb,hy b hb,smul_zero,smul_zero,zero_add]
  have first : linearPullback L (linForm a) ≠ 0 := by
    intro zero
    have e := congrArg (eval ![0,1]) zero
    rw [eval_linearPullback,evLin,map_zero] at e
    exact nz (by simpa [L] using e)
  have e := congrArg (eval ![1,0]) ((mul_eq_zero.mp eq).resolve_left first)
  rw [eval_linearPullback,map_zero] at e
  simpa [L] using e

theorem liftNormal {a : Vec k n} (nz : a ≠ 0) :
    ∃ x, a ⬝ᵥ x = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change a i ≠ 0 at hi
  exact ⟨Pi.single i (a i)⁻¹, by simp [hi]⟩

end DimensionGrowth.SharpTest

