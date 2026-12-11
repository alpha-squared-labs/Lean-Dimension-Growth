/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The eight-variable endpoint estimates reduced to its masked nonopposite-scalar transform on
eight variables. The two-prime estimate uses the original height box. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

def eightEffectiveModel {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  determinantSection (geometric F) 1 ∨ geomNormal F 3 5 (fun _ ↦ True)

/-- Quantitative local input for `Claim.ternaryQuadricsOrRankOneSection`. The discarded geometric
locus is chosen before the additive character. Complexity, threshold and amplitude are uniform
across all residue fields and all cubics. -/
def EightVariableNonoppositeRows (family : (k : Type) → [Field k] → (n : ℕ) → Poly k n → Prop) : Prop :=
  ∃ (p z b : ℕ) (T : List (ℝ × ℕ)) (C : ℝ), 0 ≤ C ∧
    (∀ a∈T, 5*a.1-a.2 ≤ 19) ∧
    ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 8), max 3 p < ringChar k →
      geoForm 3 G → family k 8 G →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z z ∧ codimAtLeast Z 2 ∧
        ∀ ψ : AddChar k ℂ, ψ≠1 → rows (fun v : Vec k (8+8) ↦ if front v=0 then 0 else
          scalarPiece ψ G {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C

def EightModelNonoppositeRows : Prop := EightVariableNonoppositeRows (fun _ _ _ G ↦ eightEffectiveModel G)

/-- A single numerical table for one geometric family, uniform in both
the residue characteristic and the original cubic coefficients. -/
def EightModelRowsOn (model : (k : Type) → [Field k] → Poly k 8 → Prop) (T : List (ℝ × ℕ)) : Prop :=
  ∃ (p z b : ℕ) (C : ℝ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 8),
    max 3 p<ringChar k → G.IsHomogeneous 3 → model k G →
    ∃ Z : Set (Vec (Alg k) 8), complexity Z z ∧ codimAtLeast Z 2 ∧
      ∀ ψ : AddChar k ℂ, ψ≠1 → rows (fun v : Vec k (8+8) ↦ if front v=0 then 0 else
        scalarPiece ψ G {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C

private theorem rows_extendTable {k : Type} [Field k] [Fintype k] {n b d : ℕ}
    {G : Vec k n → ℂ} {A T : List (ℝ × ℕ)} {c C : ℝ} (old : rows G A b c)
    (incl : ∀ a∈A,a∈T) (more : b≤d) (room : n≤d) (scale : c≤C) : rows G T d C := by
  classical
  obtain ⟨S,geometry,count⟩ := old
  let U (a : ℝ × ℕ) : Set (Vec (Alg k) n) := if a∈A then S a else ∅
  refine ⟨U,?_,?_⟩
  · intro a _
    by_cases present : a∈A
    · simpa only [U,present,ite_true] using And.intro ((geometry a present).1.enlarge more) (geometry a present).2
    simp only [U,present,ite_false]
    exact ⟨⟨room,[],by simp,by simp,by simp⟩,Or.inl rfl⟩
  · intro x
    obtain ⟨a,ha,loc,bound⟩ := count x
    exact ⟨a,incl a ha,by simpa only [U,ha,ite_true] using loc,
      bound.trans (mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

theorem eightModelRows_of_tables {S T : List (ℝ × ℕ)}
    (s : ∀ a∈S,5*a.1-a.2≤19) (t : ∀ a∈T,5*a.1-a.2≤19)
    (det : EightModelRowsOn (fun _ _ G ↦ determinantSection (geometric G) 1) S)
    (five : EightModelRowsOn (fun _ _ G ↦ geomNormal G 3 5 (fun _ ↦ True)) T) : EightModelNonoppositeRows := by
  obtain ⟨p,z,b,c,cp,first⟩ := det
  obtain ⟨p',z',b',c',_,second⟩ := five
  refine ⟨max p p',max z z',16+b+b',S++T,max c c',cp.trans (le_max_left ..),
    fun a ha ↦ (List.mem_append.mp ha).elim (s a) (t a),?_⟩
  intro k _ _ G high geo scope
  rcases scope with detG | fiveG
  · obtain ⟨Z,cx,cod,r⟩ := first k G (lt_of_le_of_lt (max_le_max_left _ (le_max_left ..)) high) geo.1 detG
    exact ⟨Z,cx.enlarge (le_max_left ..),cod,fun ψ nt ↦ rows_extendTable (r ψ nt)
      (fun _ h ↦ List.mem_append_left _ h) (by omega) (by omega) (le_max_left ..)⟩
  obtain ⟨Z,cx,cod,r⟩ := second k G (lt_of_le_of_lt (max_le_max_left _ (le_max_right ..)) high) geo.1 fiveG
  exact ⟨Z,cx.enlarge (le_max_right ..),cod,fun ψ nt ↦ rows_extendTable (r ψ nt)
    (fun _ h ↦ List.mem_append_right _ h) (by omega) (by omega) (le_max_right ..)⟩

/-- A subfamily of the eight-variable models may use its own table if its
actual residue quotient stays in that subfamily. The opposite-scalar term
only needs the original eight-model classification. -/
theorem eightModel_box_of_familyRows (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference)
    (family : (k : Type) → [Field k] → (m : ℕ) → Poly k m → Prop)
    (included : ∀ (k : Type) [Field k] (m : ℕ) (F : Poly k m), family k m F → eightEffectiveModel F)
    (quotient : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (F : Poly k m), 3<ringChar k → geoForm 3 F →
      family k m F → effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k m →ₗ[k] Vec k 8), Function.Surjective L ∧
        F=linearPullback L G ∧ geoForm 3 G ∧ family k 8 G)
    (ordinary : EightVariableNonoppositeRows family)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ P Q : Ideal (𝓞 K),
      P ∈ primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q ∈ primeDyad K (B^(5/4:ℝ))), P ≠ Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p < ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → family (𝓞 K ⧸ Q) n G →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨p,z,b,T,C,cp,test,rows₀⟩ := ordinary
  by_cases enough : 8 ≤ n
  swap
  · refine ⟨1,one_pos,3,0,?_⟩
    intro B high P Q small big apart
    let : Q.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field Q
    let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
    let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
    intro F hom nz chr G geo model
    have rank := (quotient _ n G chr geo model).1
    exact (enough (rank ▸ effective_le_variables G)).elim
  obtain ⟨b₁,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n b
  obtain ⟨b₂,opposite⟩ := eightModel_originalOppositeRows n
  let A := quotientFrequencyTable (n-8) T
  let D := quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)
  have exps : ∀ a∈A++D, (1+(1:ℝ)/4)*a.1-(1/4)*a.2 ≤ (n:ℝ)-3-1/4 := by
    intro a ha
    rcases List.mem_append.mp ha with first | second
    · exact quotientFrequency_quarterExponent enough _ (fun q hq ↦ (test q hq).trans_eq (by norm_num)) a first
    · exact quotientFrequency_quarterExponent enough _ (fun q hq ↦ (eightVariableOpposite_quarter q hq).trans_eq (by norm_num)) a second
  obtain ⟨c,pos,B₀,box⟩ := scaledMaskedTable_goodPrimeBox budget difference K n (n+z) (b₁+b₂) (by omega)
    (C+2) (A++D) (1/4) (by norm_num) (by norm_num) exps
  refine ⟨c,pos,max 3 p,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ Q)
  letI := fieldSize
  intro F hom nz chr G geo model
  let k := 𝓞 K ⧸ Q
  have large : 3 < ringChar k := (le_max_left ..).trans_lt chr
  obtain ⟨rank,g,L,onto,eq,geom,presentation⟩ := quotient _ n G large geo model
  obtain ⟨Z,cx,cod,ordinaryZ⟩ := rows₀ k g chr geom presentation
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let bad := U ⁻¹' Z
  let S := {x : Vec k 8 | ¬geomGrid Z x}
  have mask : {y : Vec k n | ¬geomGrid bad y} = L ⁻¹' S := by
    ext x
    change (¬U (extendVec (algebraMap k (Alg k)) x)∈Z) ↔ ¬extendVec (algebraMap k (Alg k)) (L x)∈Z
    rw [geometricQuotient_extendVec]
  have cost : complexity bad (n+z) := complexity_linearPullback U cx
  have dim := codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) cod
  apply box B high P Q (by simpa only [show 1-(1:ℝ)/4=3/4 by norm_num] using small)
    (by simpa only [show 1+(1:ℝ)/4=5/4 by norm_num] using big) apart F hom nz (by rw [rank]; norm_num) bad cost dim
  intro inst ψ nt
  have instEq : inst=fieldSize := Subsingleton.elim .. 
  subst inst
  have vtx := surjectiveQuotient_vertex_of_effective L onto g eq rank
  let J (v : Vec k (n+n)) := if front v∈vertex G then 0 else
    scalarPiece ψ G {y | ¬geomGrid bad y} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)
  let O (v : Vec k (n+n)) := if front v∈vertex G then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) (front v) (back v)
  have first : rows J A b₁ C := by
    dsimp only [J]
    rw [mask,vtx,eq]
    simpa only [SetLike.mem_coe,LinearMap.mem_ker] using
      lift k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) C T cp (ordinaryZ ψ nt)
  have second : rows O D b₂ 2 := opposite k G ψ large geo nt (included k n G model)
  refine ⟨fun v ↦ J v+O v, rows_add cp (by norm_num) first second,?_⟩
  intro h away l
  have nonvertex : h ∉ vertex G := away
  simp only [J,O,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),nonvertex,ite_false]
  exact le_rfl

/-- One pair of good primes counts the whole original box, conditionally
only on the indicated eight-variable nonopposite table. -/
theorem eightModel_box_of_nonopposite (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (ordinary : EightModelNonoppositeRows)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ P Q : Ideal (𝓞 K),
      P ∈ primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q ∈ primeDyad K (B^(5/4:ℝ))), P ≠ Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p < ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → eightEffectiveModel G →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  eightModel_box_of_familyRows budget difference (fun _ _ _ G ↦ eightEffectiveModel G)
    (fun _ _ _ _ h ↦ h) (fun _ _ _ _ _ ↦ eightModel_residueQuotient) ordinary K n

end DimensionGrowth
