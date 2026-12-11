/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOrdinaryAverage
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.Differencing.Differencing
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction

/-! The single-line count with small nonzero fibres with at least six quadratic outputs. The fifth-scale
vertex estimate then suffices for the entire projective count. -/
@[expose] public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical Topology
namespace DimensionGrowth

/-- The small-fibre single-line normal presentation in `Claim.singleLineSmallFibers`. -/
abbrev singleLineSmallFibreModel {k : Type} [Field k] {n : ℕ} (f : ℕ) (G : Poly k n) : Prop :=
  singleLineBoundedFibreModel f 1 G

/-- The effective nonopposite input. The geometric deleted set is
chosen with the cubic, before the additive character. -/
def SingleLineEffectiveRowsOn (f : ℕ)
    (system : (k : Type) → [Field k] → NormalForms k 4 f → Prop) : Prop :=
  ∃ (p z b : ℕ) (T : List (ℝ × ℕ)) (C : ℝ), 0≤C ∧ (∀ a∈T,6*a.1-a.2≤5*((f+4:ℕ):ℝ)-16) ∧
    ∀ (k : Type) [Field k] [Fintype k] (G : Poly k (f+4)),max 3 p<ringChar k →
      geoForm 3 G → geomNormal G 4 f (system (Alg k)) →
      ∃ Z : Set (Vec (Alg k) (f+4)),complexity Z z ∧ codimAtLeast Z 2 ∧
        ∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun v ↦ if front v=0 then 0 else
          scalarPiece ψ G {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C

def SingleLineEffectiveRowsAt (f d : ℕ) : Prop :=
  SingleLineEffectiveRowsOn f (fun _ _ M ↦ singleLine M.base ∧ M.genericallyFinite ∧
    ∀ y ≠ 0, affineDim (M.fiber y) ≤ d)

abbrev SingleLineEffectiveNonoppositeRows (f : ℕ) : Prop := SingleLineEffectiveRowsAt f 1

/-- A certified effective quotient at the counting prime supplies both the
opposite and nonopposite rows in every original vertex dimension. -/
theorem singleLine_quotientRowsGoodPrimeBox (f : ℕ) (hf : 4≤f) (n : ℕ) (room : f+4≤n)
    (family : (k : Type) → [Field k] → Poly k n → Prop)
    (ordinary : ∃ (p z b : ℕ) (T : List (ℝ × ℕ)) (C : ℝ), 0≤C ∧
      (∀ a∈T,6*a.1-a.2≤5*((f+4:ℕ):ℝ)-16) ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),max 3 p<ringChar k → geoForm 3 F → family k F →
        effective F=f+4 ∧ ∃ (g : Poly k (f+4)) (L : Vec k n →ₗ[k] Vec k (f+4)),Function.Surjective L ∧
          F=linearPullback L g ∧ g.IsHomogeneous 3 ∧ singleLineSmallFibreModel f g ∧
          ∃ Z : Set (Vec (Alg k) (f+4)),complexity Z z ∧ codimAtLeast Z 2 ∧
            ∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun v ↦ if front v=0 then 0 else
              scalarPiece ψ g {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C)
    (K : Type) [Field K] [NumberField K] :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → family (𝓞 K ⧸ J) G →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨p,z,b,T,C,cp,budget,nonopp⟩ := ordinary
  let s := f+4
  let Q := quotientFrequencyTable (n-s) (oppositeRankTable s singleLineOppositeCost)
  let R := quotientFrequencyTable (n-s) T
  obtain ⟨v,_,oppBudget,opp⟩ := singleLine_quotientOppositeRows n f (by omega) room
  obtain ⟨e,lift⟩ := scalarPiece_nonzeroQuotientRows s n b
  have costs a (mem : a∈R++Q) : (1+(1:ℝ)/5)*a.1-(1/5)*a.2≤(n:ℝ)-3-1/5 := by
    rcases List.mem_append.mp mem with h|h
    · exact quotientFrequency_fifthExponent room T budget a h
    · linarith [oppBudget a h]
  obtain ⟨c,pos,M,mo,B₀,box⟩ := scaledMaskedTable_goodPrimeBox_of_vertex
    (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    ⟨twoPrimeDifference,arithmeticTwoPrimeDifference,vertexDisplacement_budget⟩
    K n (n+z) (e+v) (by omega) (C+2) (R++Q) (1/5) (by norm_num) (by norm_num) costs
  refine ⟨c,pos,M,mo,max 3 p,B₀,?_⟩
  intro B high P J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ J)
  let _ := fieldSize
  intro F hom nz chr G geo model vertices
  let k := 𝓞 K ⧸ J
  have char : 3<ringChar k := (le_max_left ..).trans_lt chr
  obtain ⟨rank,g,L,onto,eq,homg,smallShape,Z,cx,cod,usable⟩ := nonopp k G chr geo model
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let bad := U ⁻¹' Z
  let S := {x : Vec k s | ¬geomGrid Z x}
  have mask : {y : Vec k n | ¬geomGrid bad y}=L ⁻¹' S := by
    ext x
    change (¬U (extendVec (algebraMap k (Alg k)) x)∈Z) ↔ ¬extendVec (algebraMap k (Alg k)) (L x)∈Z
    rw [geometricQuotient_extendVec]
  obtain ⟨dim,bound,allowed⟩ : ∃ dim : ℕ, 2≤(1/5:ℝ)*(dim:ℝ) ∧
      (dim=effective G ∨ (dim=n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) := by
    rcases vertices with six|⟨ten,alone⟩
    · refine ⟨effective G,?_,Or.inl rfl⟩
      rw [rank,Nat.cast_add,Nat.cast_ofNat]
      linarith [show (6:ℝ)≤f by exact_mod_cast six]
    · exact ⟨n,by linarith [show (10:ℝ)≤n by exact_mod_cast ten],Or.inr ⟨rfl,alone⟩⟩
  apply box B high P J (by simpa only [show 1-(1:ℝ)/5=4/5 by norm_num] using small)
    (by simpa only [show 1+(1:ℝ)/5=6/5 by norm_num] using big) apart F hom nz dim bound allowed bad
    (complexity_linearPullback U cx) (codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) cod)
  intro inst ψ nt
  have same : inst=fieldSize := Subsingleton.elim ..
  subst inst
  let A (z : Vec k (n+n)) := if L (front z)=0 then 0 else
    scalarPiece ψ G {y | ¬geomGrid bad y} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  let D (z : Vec k (n+n)) := if L (front z)=0 then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  have first : rows A R e C := by
    dsimp only [A]
    rw [mask,eq]
    exact lift k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) C T cp (usable ψ nt)
  have second : rows D Q v 2 := opp k ψ char nt g G L onto eq homg smallShape
  refine ⟨fun z ↦ A z+D z,rows_add cp (by norm_num) first second,?_⟩
  intro h away l
  have kh : L h≠0 := by
    rw [surjectiveQuotient_vertex_of_effective L onto g eq rank] at away
    exact away
  simp only [A,D,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),kh,ite_false]
  exact le_rfl

/-- At a pair of good primes the full integral box follows from a table
on the residue-field effective quotient. The vertex contribution uses either six
outputs or a short-free original shift pool in at least ten coordinates. -/
theorem singleLine_systemGoodPrimeBox (f : ℕ) (hf : 4≤f)
    (system : (k : Type) → [Field k] → NormalForms k 4 f → Prop)
    (inside : ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 f), system k M →
      singleLine M.base ∧ M.genericallyFinite ∧ ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1)
    (ordinary : SingleLineEffectiveRowsOn f system) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → geomNormal G 4 f (system (Alg (𝓞 K ⧸ J))) →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨p,z,b,T,C,cp,budget,nonopp⟩ := ordinary
  apply singleLine_quotientRowsGoodPrimeBox f hf n room
    (fun k _ F ↦ geomNormal F 4 f (system (Alg k))) _ K
  refine ⟨p,z,b,T,C,cp,budget,?_⟩
  intro k _ _ G chr geo model
  have char : 3<ringChar k := (le_max_left ..).trans_lt chr
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨rank,g,L,onto,eq,geog,shape⟩ := normalForms_residueQuotient _
    (fun M _ h present hG ↦ M.genericallyFinite_effective present ((inside _ M h).2.1) hG) char geo model
  have smallShape : singleLineSmallFibreModel f g := by
    obtain ⟨M,present,member⟩ := shape
    exact ⟨M,present,inside _ M member⟩
  obtain ⟨Z,cx,cod,usable⟩ := nonopp k g chr geog shape
  exact ⟨rank,g,L,onto,eq,geog.1,smallShape,Z,cx,cod,usable⟩

/-- The prescribed nonzero-fibre dimension is retained by the effective
quotient at the large prime. -/
theorem singleLine_boundedFibreGoodPrimeBox (f d : ℕ) (hf : 4≤f) (hdim : d≤1)
    (ordinary : SingleLineEffectiveRowsAt f d) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → singleLineBoundedFibreModel f d G →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  singleLine_systemGoodPrimeBox f hf _ (fun _ _ _ M h ↦
    ⟨h.1,h.2.1,fun y ny ↦ (h.2.2 y ny).trans (by exact_mod_cast hdim)⟩) ordinary K n room

theorem singleLine_goodPrimeBox_of_vertex (f : ℕ) (hf : 4≤f)
    (ordinary : SingleLineEffectiveNonoppositeRows f) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → singleLineSmallFibreModel f G →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  singleLine_boundedFibreGoodPrimeBox f 1 hf le_rfl ordinary K n room

/-- At a pair of good primes the full integral box follows from a table
on the residue-field effective quotient. This includes the true vertex. -/
theorem singleLine_goodPrimeBox_of_nonopposite (f : ℕ) (hf : 6≤f)
    (ordinary : SingleLineEffectiveNonoppositeRows f) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → singleLineSmallFibreModel f G →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,_,_,p,B₀,box⟩ := singleLine_goodPrimeBox_of_vertex f (by omega) ordinary K n room
  refine ⟨c,cp,p,B₀,?_⟩
  intro B high P J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro F hom nz chr G geo model
  exact box B high P J small big apart F hom nz chr geo model (Or.inl hf)

/-- The bounded-coefficient integral cubic admits two suitable primes
in the required dyads, uniformly over the fixed number field. In the short-free
case all nonzero differences survive outside the reduced vertex. -/
theorem singleLine_boundedFibreIntegralBox (f d : ℕ) (hf : 4≤f) (hdim : d≤1)
    (ordinary : SingleLineEffectiveRowsAt f d) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (room : f+4≤n) (A D : ℝ) (one : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → singleLineBoundedFibreModel f d G →
      (6≤f ∨ (10≤n ∧ largeCoefficients G (D*B^(19/25:ℝ)) ∧ shortFree G (M*B))) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,M,mo,p,B₁,box⟩ := singleLine_boundedFibreGoodPrimeBox f d hf hdim ordinary K n room
  obtain ⟨B₄,nonvertex⟩ := scaledShiftPool_nonvertex K n D M oneD mo
  obtain ⟨_,_,_,B₂,primes⟩ := singleLine_boundedFibreDyadicPrime K n f d (by omega) hdim A 1 one le_rfl
  obtain ⟨B₃,large⟩ := eventually_atTop.mp <|
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K)
  refine ⟨c,cp,M,mo,max B₄ (max B₁ (max B₂ B₃)),?_⟩
  intro B bound F hom width G geo model vertices
  obtain ⟨shiftTime,high⟩ := max_le_iff.mp bound
  obtain ⟨time,rest⟩ := max_le_iff.mp high
  obtain ⟨early,late⟩ := max_le_iff.mp rest
  obtain ⟨P,small,_,J,big,_,ne,retain,_⟩ := primes B early F hom width geo model
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let _ := Ideal.Quotient.field P
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  have gp := (retain (𝓞 K ⧸ P) (Ideal.Quotient.mk P) (Or.inl Ideal.mk_ker)).1
  have gj := retain (𝓞 K ⧸ J) (Ideal.Quotient.mk J) (Or.inr Ideal.mk_ker)
  have nz : map (Ideal.Quotient.mk P) F≠0 := fun h ↦ gp.2.ne_zero (by simp [geometric,h])
  apply box B time P J small big ne F hom nz
    (shiftPrime_largeCharacteristic K (large B late) big (Ideal.Quotient.mk J) Ideal.mk_ker) gj.1 gj.2.2

  rcases vertices with six|⟨ten,coeff,free⟩
  · exact Or.inl six
  refine Or.inr ⟨ten,?_⟩
  intro h inPool closed
  by_contra nonzero
  have survives := nonvertex B shiftTime F (hom.map _) coeff free P small J big ne.symm h inPool nonzero
  rw [shiftIntegralPolar_map] at survives
  exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)

theorem singleLine_integralBox_of_vertex (f : ℕ) (hf : 4≤f)
    (ordinary : SingleLineEffectiveNonoppositeRows f) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (room : f+4≤n) (A D : ℝ) (one : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → singleLineSmallFibreModel f G →
      (6≤f ∨ (10≤n ∧ largeCoefficients G (D*B^(19/25:ℝ)) ∧ shortFree G (M*B))) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) :=
  singleLine_boundedFibreIntegralBox f 1 hf le_rfl ordinary K n room A D one oneD

/-- The bounded-coefficient integral cubic admits two suitable primes
in the required dyads, uniformly over the fixed number field. -/
theorem singleLine_integralBox_of_nonopposite (f : ℕ) (hf : 6≤f)
    (ordinary : SingleLineEffectiveNonoppositeRows f) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (room : f+4≤n) (A : ℝ) (one : 1≤A) :
    ∃ c > (0:ℝ),∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → singleLineSmallFibreModel f G → CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,_,_,B₀,count⟩ := singleLine_integralBox_of_vertex f (by omega) ordinary K n room A 1 one le_rfl
  refine ⟨c,cp,B₀,?_⟩
  intro B high F hom width G geo model
  exact count B high F hom width geo model (Or.inl hf)

/-- Uniform projective `Claim.singleLineSmallFibers` with f ≥ 6 for a fixed number field, from
only the actual effective nonopposite row table. -/
theorem singleLine_boundedFibreSharp (f d : ℕ) (hf : 6≤f) (hdim : d≤1) (ordinary : SingleLineEffectiveRowsAt f d)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : sharp K n (fun F _ ↦ singleLineBoundedFibreModel f d F) := by
  by_cases fits : f+4≤n
  · exact sharp_of_scaledIntegralBoxes K n _ (fun geo na model ↦ geomNormal_cubic_scale geo.1 na model)
      (fun A one ↦ by
        obtain ⟨c,pos,_,_,B₀,box⟩ := singleLine_boundedFibreIntegralBox f d (by omega) hdim ordinary K n fits A 1 one le_rfl
        exact ⟨c,pos,B₀,fun B large F hom width geo shape ↦ box B large F hom width geo shape (Or.inl hf)⟩)
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨M,⟨L,onto,_⟩,_⟩
  exact (fits (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim

theorem singleLine_sharp_of_nonopposite (f : ℕ) (hf : 6≤f) (ordinary : SingleLineEffectiveNonoppositeRows f)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : sharp K n (fun F _ ↦ singleLineSmallFibreModel f F) :=
  singleLine_boundedFibreSharp f 1 hf le_rfl ordinary K n

end DimensionGrowth
