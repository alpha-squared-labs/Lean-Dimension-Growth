/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.Differencing.GraphShiftCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarAffineSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCompletion
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The first three genuine polar strata of the polar estimates in singular codimension at least
five, once an admissible bounded graph has been chosen for the actual displacement. The original
cubic, original cutoff and original prime pair are fixed. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
open scoped SchwartzMap Classical
namespace DimensionGrowth

def polarGraphShear {k : Type} [Field k] {m s : ℕ} (L : Vec k m →ₗ[k] Vec k s) :
    Vec k (m+s) →ₗ[k] Vec k (m+s) where
  toFun y := Fin.append (front y) (back y+L (front y))
  map_add' x y := by
    have hd : front (m:=m) (n:=s) (x+y)=front x+front y := rfl
    rw [hd,map_add]
    funext i;cases i using Fin.addCases <;> simp [front,back,add_add_add_comm,-Fin.natAdd_eq_addNat]
  map_smul' a x := by
    have hd : front (m:=m) (n:=s) (a • x)=a • front x := rfl
    rw [hd,map_smul]
    funext i;cases i using Fin.addCases <;> simp [front,back,mul_add,-Fin.natAdd_eq_addNat]

theorem polarGraphShear_append {k : Type} [Field k] {m s : ℕ} (L : Vec k m →ₗ[k] Vec k s)
    (x : Vec k m) (z : Vec k s) :
    polarGraphShear L (Fin.append x z)=Fin.append x (z+L x) := by
  have hd : front (Fin.append x z)=x := funext fun j ↦ Fin.append_left _ _ j
  have tl : back (Fin.append x z)=z := funext fun j ↦ Fin.append_right _ _ j
  change Fin.append _ (_+L _)=_
  rw [hd,tl]

/-- The finite correlation of the original smoothed centered indicator,
over any fixed number field, on any bounded integral graph satisfying
the geometric leading-form tests at the given large prime. The graph is
quantified after the primes, the equation and the displacement. -/
theorem polarSlice_graphCorrelation (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (m s : ℕ) (hm : m∈[5,6]) (smooth : Bool) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀ < ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K ⧸ J) (m+s)), F.IsHomogeneous 3 →
        ∀ h : Vec (𝓞 K) (m+s), (∀ i, h i∈I ∧ integralWidth (h i:K) (A*B)) →
        ∀ (lift : Vec (𝓞 K) m → Vec (𝓞 K) s) (L : Vec (𝓞 K ⧸ J) m →ₗ[𝓞 K ⧸ J] Vec (𝓞 K ⧸ J) s),
        let red := Ideal.Quotient.mk J
        (∀ x, red ∘ lift x = L (red ∘ x)) →
        (∀ x,shiftProduct b w t ht (front h) x ≠ 0 → ∀ i,integralWidth (lift x i:K) (A*B)) →
        let F' := linearPullback (polarGraphShear L) F
        let d := Fin.append (front (red ∘ h)) (back (red ∘ h)-L (front (red ∘ h)))
        let F₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) F'
        let Q₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) (polar F' d)
        F₀≠0 → Q₀≠0 → singularCone (geometric F₀)⊆{0} →
        affineDim {x | eval x (geometric Q₀)=0 ∧ eval x (geometric F₀)=0}=↑(m-2) →
        dimAtMost (singularCI ![geometric Q₀,geometric F₀]) 1 →
        (smooth=true → singularCI ![geometric Q₀,geometric F₀] ⊆ {0}) →
        ∀ f : Vec (𝓞 K) (m+s) →₀ ℝ, (∀ y,f y=cutoffProduct b u t y*centeredReal F (red ∘ y)) →
        |finiteShiftPair f f h| ≤ C*B^((s:ℝ)+polarSliceExponent m smooth) := by
  obtain ⟨v,vp,p,B₁,localBound⟩ := polarSlice_originalSum slice weil budget K m hm smooth b w A ao
  obtain ⟨c,cp,B₂,globalBound⟩ := originalBox_graphSlices K m s b u w hw A ao
  refine ⟨c*v,mul_nonneg cp vp,max p 3,max (max 1 B₁) B₂,?_⟩
  intro B high t ht vol width I J sm big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ large prime ψ nontriv F hom h box lift L red mapped lifted F' d F₀ Q₀ nzF nzQ smoothF dim iso clean f values
  let k := 𝓞 K ⧸ J
  have char : 3<ringChar k := (le_max_right ..).trans_lt large
  have nonzero (j : ℕ) (jp : 0<j) (small : j≤3) : (j:k)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd jp ((ringChar.spec k j).mp zero))
  let _ : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have early := (le_max_left ..).trans high
  have bo : 1≤B := (le_max_left ..).trans early
  have bp := zero_lt_one.trans_le bo
  let G (y : Vec (𝓞 K) (m+s)) := centered F Set.univ (red ∘ y+red ∘ h)*centered F Set.univ (red ∘ y)
  let X := v*B^(polarSliceExponent m smooth)
  have xp : 0≤X := mul_nonneg vp (Real.rpow_nonneg bp.le _)
  have shift : polarGraphShear L d = red ∘ h := by
    rw [show d=Fin.append _ _ from rfl,polarGraphShear_append,sub_add_cancel]
    exact Fin.append_castAdd_natAdd
  have localSum (z : Vec (𝓞 K) s) (l : Vec k m) :
      ‖∑' x,shiftProduct b w t ht (front h) x*G (Fin.append x (z+lift x))*ψ (dot l (red ∘ x))‖ ≤ X := by
    obtain ⟨q,a,dq,da,iq,ia,on⟩ := polarSlice_parallelEquations F' (homogeneous_linearPullback _ hom)
      d nzF nzQ (red ∘ z)
    have estimate := localBound B ((le_max_right ..).trans early) t ht vol I J sm big distinct
      ((le_max_left ..).trans_lt large) prime q a ψ nontriv dq da
      (by change singularCone (atInfinity a)⊆{0};rw [ia];exact smoothF)
      (by rw [iq,ia];exact dim) (by rw [iq,ia];exact iso) (by rw [iq,ia];exact clean)
      (front h) (fun i ↦ box (i.castAdd s)) l
    have repr (x : Vec (𝓞 K) m) : polarGraphShear L (Fin.append (red ∘ x) (red ∘ z)) =
        red ∘ Fin.append x (z+lift x) := by
      rw [polarGraphShear_append,←mapped]
      funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have same (x : Vec (𝓞 K) m) : G (Fin.append x (z+lift x)) =
        centered (a+q) Set.univ (red ∘ x) * centered a Set.univ (red ∘ x) := by
      obtain ⟨first,second⟩ := on (red ∘ x)
      change _=eval _ (linearPullback (polarGraphShear L) F) at first second
      rw [eval_linearPullback,repr] at first
      rw [eval_linearPullback,map_add (polarGraphShear L),repr,shift] at second
      simp only [G,centered,Set.mem_univ,ite_true,first,second]
    simpa only [same,mul_assoc] using estimate
  have total := globalBound B ((le_max_right ..).trans high) t ht vol width J big ψ nontriv h G X xp lift L
    mapped lifted localSum
  obtain ⟨T,grid,_⟩ := cutoffGrid (K:=K) (m+s) bo ao
  have finite : (Function.support (cutoffProduct (m:=m+s) b u t)).Finite :=
    T.finite_toSet.subset (fun x hx ↦ (grid x).mpr (width _ x hx))
  obtain ⟨f₀,vals,identity⟩ := finiteCutoffCorrelation b u w (fun z ↦ (hw z).1) J (centeredReal F) t ht finite
  have equal : f=f₀ := DFunLike.ext _ _ fun y ↦ (values y).trans (vals y).symm
  have matchSum : (finiteShiftPair f f h:ℂ)=(∑' y,shiftProduct b w t ht h y*G y) := by
    rw [equal]
    have given := identity h
    change (finiteShiftPair f₀ f₀ h:ℂ) = ∑' y,shiftProduct b w t ht h y *
        ((centeredReal F (red ∘ y+red ∘ h):ℂ)*(centeredReal F (red ∘ y):ℂ)) at given
    simpa only [centeredReal_coe,G] using given
  calc
    _ = ‖(finiteShiftPair f f h:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ c*B^s*X := matchSum ▸ total
    _ = _ := by dsimp only [X];rw [Real.rpow_add bp,Real.rpow_natCast];ring

end DimensionGrowth
