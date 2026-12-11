/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalDirections
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The regular original-box classes of a singular subspace. Counting
the directions and the classes at each direction cancels the height
of the span of the bounded integral vectors. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- All classes whose actual difference space contains a rank-three
polar satisfy the required original-box exponent. The constant is
uniform in the cubic, the singular subspace and the selected point set. -/
theorem regularPolarClass_count (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 2 ≤ B → X ⊆ zeroBox F B →
      CardBound (regularPolarClassPoints F D X) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨c,hc,encoding⟩ := regularPolarClass_encodings K n
  obtain ⟨d,hd,directions⟩ := shortSubspaceBox_count latticeMinima K n
  obtain ⟨e,he,images⟩ := smallRadical_integralPolarImage K n η pos
  let a := d*c^n
  have ap : 0 < a := mul_pos (zero_lt_one.trans_le hd) (pow_pos (zero_lt_one.trans_le hc) _)
  refine ⟨a*(4*e),by positivity,?_⟩
  intro F D B X hom singular two box
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  let T := regularPolarClassPoints F D X
  let U := integralBoxSpan D (c*B)
  let j := finrank K U
  let J := planeHeight U
  have jp : 0 < J := Height.mulHeight_pos _
  let E := e*J*B^((n:ℝ)-j-2+η)
  have ep : 0 ≤ E := by dsimp only [E]; positivity
  have sub : U ≤ D := integralBoxSpan_le .. 
  let G := {h ∈ D | h ∈ integralBox K n (c*B) ∧ geoForm 2 (polar F h)}
  have short : CardBound G (a*B^j/J) := by
    apply ((directions D (c*B) (one_le_mul_of_one_le_of_one_le hc one)).subset
      (S:=G) (fun _ hh ↦ ⟨hh.1,hh.2.1⟩)).weaken
    change d*(c*B)^j/J ≤ (d*c^n)*B^j/J
    rw [mul_pow,← mul_assoc]
    apply div_le_div_of_nonneg_right _ jp.le
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg bp.le _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (U.finrank_le.trans_eq (finrank_fin_fun K))) (zero_le_one.trans hd)
  choose tag f inj good using encoding F D X B hom singular one box
  let part (h : G) := {x ∈ T | f (D.mkQ x) x = h.val}
  have all : CardBound T ((a*B^j/J)*(4*E)) := by
    refine cardBound_of_set_cover short T part ?_ (by positivity) ?_
    · intro x hx
      have ⟨dmem,small,geom,_⟩ := good _ x hx rfl
      exact ⟨⟨_,dmem,small,geom⟩,hx,rfl⟩
    · intro h
      let cut := {x ∈ X | eval x (polar F h.val)=0}
      let π := U.liftQ D.mkQ (by simpa only [Submodule.ker_mkQ] using sub)
      have bound : CardBound (U.mkQ '' cut) E :=
        images F D U B X h hom singular sub h.property.1 h.property.2.2 two (fun _ hx ↦ (box hx).1)
      have imgs : CardBound (π '' (U.mkQ '' cut)) E := ⟨bound.1.image _,
        (Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
      let cells (i : Fin 4) := {x ∈ part h | tag (D.mkQ x) x=i}
      have single (i) : CardBound (cells i) E := by
        have maps : Set.MapsTo D.mkQ (cells i) (π '' (U.mkQ '' cut)) := by
          rintro x ⟨⟨hx,eq⟩,_⟩
          have zero := (good _ x hx rfl).2.2.2
          rw [eq] at zero
          exact ⟨U.mkQ x,Set.mem_image_of_mem U.mkQ (show x ∈ cut from ⟨hx.1,zero⟩),rfl⟩
        have unique : (cells i).InjOn D.mkQ := by
          rintro x ⟨⟨hx,hf⟩,ht⟩ y ⟨⟨hy,hf'⟩,ht'⟩ eq
          apply inj (D.mkQ x) (show x ∈ {z ∈ T | D.mkQ z=D.mkQ x} from ⟨hx,rfl⟩)
            (show y ∈ {z ∈ T | D.mkQ z=D.mkQ x} from ⟨hy,eq.symm⟩)
          rw [← eq] at hf' ht'
          exact Prod.ext (ht.trans ht'.symm) (hf.trans hf'.symm)
        exact ⟨Set.Finite.of_injOn maps unique imgs.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps unique imgs.1)).trans imgs.2⟩
      simpa only [Fintype.card_fin,Nat.cast_ofNat] using
        cardBound_of_finite_cover (part h) cells (fun x hx ↦ ⟨_,hx,rfl⟩) single
  apply all.weaken
  have exponent : (n:ℝ)-2+η=j+((n:ℝ)-j-2+η) := by ring
  rw [exponent,Real.rpow_add bp,Real.rpow_natCast]
  change a*B^j/J*(4*(e*J*B^((n:ℝ)-j-2+η))) ≤ _
  exact le_of_eq (by field_simp [jp.ne'])

/-- The regular-class estimate in `Claim.conjugateRadicalPair` applies to the actual
descended sum of both geometric radicals, in every original dimension. -/
theorem conjugateRadical_regularClassCount (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ) (D : Submodule K (Vec K n))
      (A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)) (R R' : ℕ),
      F.IsHomogeneous 3 → normalFlag (geometric F) A S H R → normalFlag (geometric F) A' S' H R' →
      A' ≤ S → baseSpace D=A ⊔ A' → 2 ≤ B →
      CardBound (regularPolarClassPoints F D (zeroBox F B)) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨C,posC,count⟩ := regularPolarClass_count K n η pos
  exact ⟨C,posC,fun F B D _ _ _ _ _ _ _ hom flag flag' shared sum two ↦
    count F D B (zeroBox F B) hom (conjugateRadicals_groundSumSingular hom flag flag' shared sum) two Set.Subset.rfl⟩

end DimensionGrowth
