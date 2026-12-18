/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.VisibleRestrictions
public import DimensionGrowth.Sharp.PureSplit
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}


variable [Infinite k]

def primeOn (S : Submodule k (Vec k n)) (P : Poly k n) :=
  ∃ (m : ℕ) (L : Vec k m →ₗ[k] Vec k n), Function.Injective L ∧ L.range = S ∧
    Irreducible (linearPullback L P)

def integralAt (F : Poly k (n+1)) (h : Vec k (n+1)) :=
  ∀ L : Vec k n →ₗ[k] Vec k (n+1), Function.Injective L → L.range = flat h →
    Irreducible (linearPullback L F)

theorem noLinearOn {F : Poly k (n+1)} {h : Vec k (n+1)}
    (ne : h ≠ 0) (out : ¬hasLineFactor F h)
    {L : Vec k n →ₗ[k] Vec k (n+1)} (inj : Function.Injective L) (ran : L.range = flat h) :
    noLin (linearPullback L F) := by
  have sur : Function.Surjective (dualRows L) :=
    (dotProductEquiv k _).symm.surjective.comp
      ((LinearMap.dualMap_surjective_iff.mpr inj).comp (dotProductEquiv k _).surjective)
  have mem : h ∈ (dualRows L).ker := by
    rw [LinearMap.mem_ker]
    apply (dotProductEquiv k _).injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    have hx : L x ∈ flat h := ran ▸ (show L x ∈ L.range from ⟨x,rfl⟩)
    exact (dualDot L h x).trans hx
  have rk := (dualRows L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have ker := (rankOneSpan mem ne (by omega)).symm
  exact fun a na dvd ↦ out (lineFromRows ne ran sur ker a na dvd)

theorem nonzeroOn {F : Poly k (n+1)} (irr : Irreducible F) (lo : 2 ≤ F.totalDegree)
    {h : Vec k (n+1)} (ne : h ≠ 0) {L : Vec k n →ₗ[k] Vec k (n+1)} (ran : L.range = flat h) :
    linearPullback L F ≠ 0 := by
  obtain ⟨x,hx,nz⟩ := noHyperplane irr lo ne
  obtain ⟨v,rfl⟩ : x ∈ L.range := by rw [ran];exact hx
  intro e
  exact nz (by rw [←eval_linearPullback,e,map_zero])

theorem quadraticCut {G : Poly k n} (hom : G.IsHomogeneous 2) (irr : Irreducible G)
    (size : 6 ≤ n) (esc : spread U g) : ∀ᶠ i in U, primeOn (flat (g i)) G := by
  have deg := hom.totalDegree irr.ne_zero
  have out := excludesLine irr (by omega) (by omega) esc
  filter_upwards [out,esc.nonzero (by omega)] with i good ne
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨L,inj,ran,_,_⟩ := restrictRows ne
    exact ⟨_,L,inj,ran,irreducibleQuad (homogeneous_linearPullback L hom)
      (nonzeroOn irr deg.ge ne ran) (noLinearOn ne good inj ran)⟩

theorem primeOn.visible {S : Submodule k (Vec k n)} {P : Poly k n} (pr : primeOn S P) :
    visible S P := by
  obtain ⟨m,L,_,ran,irr⟩ := pr
  by_contra miss
  apply irr.ne_zero
  apply MvPolynomial.funext
  intro x
  rw [eval_linearPullback,map_zero]
  exact Classical.byContradiction (fun nz ↦ miss ⟨L x,ran ▸ (show L x ∈ L.range from ⟨x,rfl⟩),nz⟩)

theorem primeOn.cut {S : Submodule k (Vec k n)} {P : Poly k n} (pr : primeOn S P)
    (hom : P.IsHomogeneous 2) (big : 6 ≤ finrank k S) (esc : spread U g) :
    ∀ᶠ i in U, primeOn (S ⊓ flat (g i)) P := by
  obtain ⟨m,L,inj,ran,irr⟩ := pr
  have e := (LinearEquiv.ofInjective L inj).finrank_eq
  rw [ran,finrank_fin_fun] at e
  have step := quadraticCut (homogeneous_linearPullback L hom) irr (by omega) (esc.pull inj)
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

