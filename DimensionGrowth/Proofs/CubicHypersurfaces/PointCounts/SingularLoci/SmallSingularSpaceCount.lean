/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteSquareSpace
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteSquareSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingularPlanes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! An original singular subspace of arbitrary codimension in a cubic
with at most nine effective variables and a rank-eight point on the cubic.
If the entire subspace is a section vertex, its height already permits the
two-direction estimate. Otherwise each remaining difference space is proper. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem lowPolarFibre_invariant {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (eff : effective F ≤ 9) (S : Submodule k (Vec k n))
    (proper : S ≠ ⊤) (sing : (S : Set _) ⊆ singularCone F) (X : Set (Vec k n))
    (zeros : ∀ x ∈ X, eval x F = 0) (p : Vec k n) (hp : p ∈ X) (high : 8 ≤ (hessian F p).rank) :
    let P := quotientFibreSpan S X p
    (∀ h ∈ P, (hessian F h).rank ≤ 2) →
    ((∀ h ∈ P, h ∈ vertex F) ∨ ∃ h ∈ P, h ∉ vertex F ∧ ¬Irreducible (polar F h)) →
    ∃ H, invariantSection F H P := by
  intro P low alt
  by_cases null : P ≤ (hessian F p).mulVecLin.ker
  · have sub : P ≤ S := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,eq⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
    let : Module.Finite k (Submodule.span k ((fun v ↦ polar F v) '' ((hessian F p).mulVecLin.ker:Set _))) :=
      polarSpanFinite F _
    apply singlePolarSection hom S P sub sing proper _ alt
    exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono null))).trans
      (hessianKernel_directionalRank hom eff p high)
  exact fiveSingleLineFinite_activeMarkedSection hom S sing X zeros p hp high (Or.inr null) low

/-- Count the integral zeros in the original box when a singular
codimension-`m` space has relative height at most `D B^((n-m-3)/2)`. -/
theorem smallSingularSpace_rankEightBox (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hn : 10 ≤ n) (room : m+3 ≤ n) (D ε : ℝ) (unit : 1 ≤ D) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → effective F ≤ 9 → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B →
      shortFree F B → finrank K S+m=n → (S:Set _) ⊆ singularCone F →
      planeHeight S ≤ D*B^(((n:ℝ)-m-3)/2) →
      (∃ x : Vec (Alg K) n, eval x (geometric F)=0 ∧ 8 ≤ (hessian (geometric F) x).rank) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  let t := ((n:ℝ)-m-1)/2
  have space : (m:ℝ)+3 ≤ n := by exact_mod_cast room
  have ht : 1 ≤ t := by dsimp [t]; linarith
  obtain ⟨s,sp,sectionBound⟩ := linearSection_pair_zeroBox K n (by omega) D ε unit ep
  obtain ⟨c,cp,classes⟩ := singularPolarClasses_of_rankBound K n m hn t D ε ht unit ep
  obtain ⟨a,ap,cut⟩ := onCubicRankEight_lowHessianBox K n
  refine ⟨s+(a+c),by positivity,?_⟩
  intro F S B geo eff normal two coeff free dim sing price hit
  have one : 1 ≤ B := by linarith
  have rankS : (finrank K S : ℝ) + m = n := by exact_mod_cast dim
  have scale := Real.rpow_nonneg (show 0 ≤ B by linarith) ((n:ℝ)-2+ε)
  by_cases whole : ∃ H, invariantSection F H S
  · obtain ⟨H,inv⟩ := whole
    have bound := sectionBound F H S B geo normal two coeff free inv (by omega)
      (price.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith))
        (zero_le_one.trans unit)))
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v hu hv)
    exact bound.weaken (mul_le_mul_of_nonneg_right (by linarith) scale)
  let Z := {p ∈ zeroBox F B | 8 ≤ (hessian F p).rank}
  have box : Z ⊆ zeroBox F B := fun _ hp ↦ hp.1
  have proper : S ≠ ⊤ := by
    intro eq
    apply geo.irreducible.ne_zero
    apply MvPolynomial.funext
    intro x
    simpa using (sing (show x ∈ S by rw [eq]; trivial)).1
  have budget : (n:ℝ)-2-m-t = ((n:ℝ)-m-3)/2 := by dsimp [t]; ring
  have count := classes F S B Z box geo normal two coeff free dim sing (budget ▸ price) (by
    intro p hp P low alt
    obtain ⟨H,inv⟩ := lowPolarFibre_invariant geo.1 eff S proper sing Z
      (fun _ h ↦ h.1.2) p hp hp.2 low alt
    have sub : P ≤ S := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,eq⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
    have strict : P < S := lt_of_le_of_ne sub (fun eq ↦ whole ⟨H,eq ▸ inv⟩)
    have less : finrank K P + 1 ≤ finrank K S := Submodule.finrank_lt_finrank_of_lt strict
    have realLess : (finrank K P : ℝ)+1 ≤ finrank K S := by exact_mod_cast less
    exact ⟨by dsimp [t]; linarith,fun _ ↦ ⟨H,inv⟩⟩)
  have capped := (cut F B geo hit two).weaken (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (le_add_of_nonneg_right ep.le)) ap.le)
  have combined := (capped.union count).subset (S := zeroBox F B) (fun p hp ↦ by
    by_cases high : 8 ≤ (hessian F p).rank
    · exact Or.inr ⟨hp,high⟩
    exact Or.inl ⟨hp,by omega⟩)
  apply combined.weaken
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) scale

/-- The original projective bound for every rational singular space of
the specified codimension in the five-output single-line small-fibre family. -/
theorem fiveSingleLineFinite_singularSpaceProjective (K : Type) [Field K] [NumberField K]
    (n m : ℕ) (hn : 10 ≤ n) (room : m+3 ≤ n) (D : ℝ) (unit : 1 ≤ D) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ fiveSingleLineFiniteLevels F ∧ coeffHeight F ≤ B ∧
      shortFree F (M*B) ∧ ∃ S : Submodule K (Vec K n), finrank K S+m=n ∧
        (S:Set _) ⊆ singularCone F ∧ planeHeight S ≤ D*B^(((n:ℝ)-m-3)/2)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,unitR,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,unitR,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,count⟩ := smallSingularSpace_rankEightBox K n m hn room D ε unit ep
  have rp := zero_lt_one.trans_le unitR
  refine ⟨C*R^((n:ℝ)-2+ε),mul_pos pos (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨model,coeff,free,S,dim,sing,height⟩
  have bp : 0 < B := by linarith
  have grow : B ≤ R*B := le_mul_of_one_le_left bp.le unitR
  have cod := singleLineSmallFibres_singularCodim (f:=5) model
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := cod
    rintro ⟨j,dj,hj⟩
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  obtain ⟨N,form,_,finite,_⟩ := model
  have eff : effective F=9 := genericallyFiniteNormal_effective geo.1 N form finite
  have space : (m:ℝ)+3 ≤ n := by exact_mod_cast room
  have raw := count F S (R*B) geo eff.le normal (two.trans grow) (coeff.trans grow) free dim sing
    (height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by linarith)) (zero_le_one.trans unit)))
    (N.genericallyFinite_sectionHessian (geo.1.map _) form finite 0)
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]))⟩

end DimensionGrowth
