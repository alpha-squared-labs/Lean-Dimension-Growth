/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryLargeSlopeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! The large-slope count on the actual rectangular quotient. The four
middle sides are multiplied individually, using their weight sum. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem middleCount (K : Type) [Field K] [NumberField K] (v : Vec ℝ 4)
    (B D : ℝ) (big : 1≤B) (unit : 1≤D) (positive : ∀ i,0≤v i) (sum : ∑ i,v i≤2) :
    CardBound (rectBox (K:=K) (fun i ↦ D*B^(1+19/25*v i)))
      (((3:ℝ)^finrank ℚ K)^4*D^4*B^(138/25:ℝ)) := by
  let R (i : Fin 4) := D*B^(1+19/25*v i)
  have bp := zero_lt_one.trans_le big
  have dp := zero_lt_one.trans_le unit
  have sides (i : Fin 4) : 1≤R i :=
    one_le_mul_of_one_le_of_one_le unit (Real.one_le_rpow big (by have := positive i; positivity))
  have bound := CardBound.pi (fun i ↦ integralWidth_card K (R i) (sides i))
  apply bound.weaken
  have expo : (∑ i, (1+19/25*v i))≤138/25 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    linarith
  calc
    _ = ((3:ℝ)^finrank ℚ K)^4*(D^4*B^(∑ i, (1+19/25*v i))) := by
      simp only [R,Finset.prod_mul_distrib,Fin.prod_const,Real.rpow_sum_of_pos bp]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big expo) (by positivity)) (by positivity)

/-- The large-source estimate holds on the entire anisotropic nine-coordinate
quotient when the three heaviest partials span all binary quadrics. -/
theorem nineBinary_rectangularLargeSlopes (pub : Claim.publishedCounting)
    (K : Type) [Field K] [NumberField K] (D : ℝ) (unit : 1≤D) :
    ∃ C>(0:ℝ),∀ (G : Poly K 9) (w : Vec ℝ 9) (T : Vec ℝ 9) (B : ℝ),
      G.IsHomogeneous 3 → effective G=9 → normalWeights G w → nineBinaryHeavyPartials G (Tuple.sort w) →
      w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1 → 18/19<w (Tuple.sort w 6) → 1≤B →
      (∀ i,T i≤D*B^(1+19/25*w i)) →
      CardBound {y∈rectBox T | eval y G=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight (nineBinaryLight (Tuple.sort w) y)} (C*B^10) := by
  let A := ((3:ℝ)^finrank ℚ K)^4
  obtain ⟨c,pc,boxes⟩ := nineBinary_largeSlopeBox pub K D A unit (by dsimp only [A]; positivity)
  refine ⟨c,pc,?_⟩
  intro G w T B hom rank weights binary first large big cap
  let σ := Tuple.sort w
  let u := w ∘ σ
  let v (i : Fin 4) := w (σ ((Fin.natAdd 2 i).castAdd 3))
  let V := rectBox (K:=K) (fun i ↦ D*B^(1+19/25*v i))
  let U := D*B^(51/50:ℝ)
  let W := D*B^(44/25:ℝ)
  have dp := zero_lt_one.trans_le unit
  have order : Monotone u := Tuple.monotone_sort w
  obtain ⟨light,mid⟩ := nineBinaryHeavyPartials_lightMiddle hom rank weights binary first large
  have high (i : Fin 3) : 1/2<w (σ (Fin.natAdd 6 i)) := by
    have le := order (show (6:Fin 9)≤Fin.natAdd 6 i by change 6≤6+i.val; omega)
    change 18/19<u 6 at large
    change 1/2<u (Fin.natAdd 6 i)
    linarith
  have hmid : ∑ i,v i≤2 := by
    rw [Fin.sum_univ_four]
    exact mid
  have middle := middleCount K v B D big unit (fun i ↦ (weights.1 _).1) hmid
  have bound := boxes G w σ hom weights high binary rank B V big middle
  let put (z : Vec K 2 × Vec K 4 × Vec K 3) := nineBinaryCoordinates σ z.1 z.2.1 z.2.2
  let X := {z : Vec K 2 × Vec K 4 × Vec K 3 | z.1∈integralBox K 2 U ∧ z.2.1∈V ∧ z.2.2∈integralBox K 3 W ∧
    eval (put z) G=0 ∧ 2*B^(1/8:ℝ)<Height.mulHeight z.1}
  have img : CardBound (put '' X) (c*B^10) :=
    ⟨bound.1.image put,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
  apply img.subset
  rintro y ⟨sides,on,lg⟩
  let t := nineBinaryLight σ y
  let m := nineBinaryMiddle σ y
  let h := nineBinaryHeavy σ y
  have assemble : put (t,m,h)=y := by
    let f := y ∘ σ
    change Fin.append (Fin.append (fun i : Fin 2 ↦ f ((i.castAdd 4).castAdd 3))
      (fun i : Fin 4 ↦ f ((Fin.natAdd 2 i).castAdd 3))) (fun i : Fin 3 ↦ f (Fin.natAdd 6 i)) ∘ σ.symm = y
    rw [Fin.append_castAdd_natAdd (m:=2) (n:=4) (f:=fun i : Fin 6 ↦ f (i.castAdd 3)),Fin.append_castAdd_natAdd (m:=6) (n:=3) (f:=f)]
    funext j
    simp [f]
  have tc (i : Fin 2) : T (σ (i.castAdd 7))≤U :=
    (cap _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by
      have h := light i
      change w (σ (i.castAdd 7))<1/38 at h
      linarith)) dp.le)
  have hc (i : Fin 3) : T (σ (Fin.natAdd 6 i))≤W :=
    (cap _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by
      have h := (weights.1 (σ (Fin.natAdd 6 i))).2
      linarith)) dp.le)
  have coords (n : ℕ) (r : Fin n → Fin 9) (b : ℝ) (bd : ∀ j,T (r j)≤b) :
      (fun j ↦ y (r j))∈integralBox K n b :=
    ⟨fun j ↦ (sides _).1,fun j z ↦ ((sides _).2 z).trans (bd j)⟩
  have mc : m∈V := fun i ↦ ⟨(sides _).1,fun z ↦ ((sides _).2 z).trans (cap _)⟩
  exact ⟨(t,m,h),⟨coords _ _ _ tc,mc,coords _ _ _ hc,assemble ▸ on,lg⟩,assemble⟩

end DimensionGrowth
