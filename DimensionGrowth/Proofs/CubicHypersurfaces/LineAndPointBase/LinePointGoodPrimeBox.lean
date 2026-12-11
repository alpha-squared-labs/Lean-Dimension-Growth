/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalEndpointRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox

/-! The original two-prime box in the five- and six-output part of the count with a base line and
isolated points. Both endpoint deletions above the true vertex quotient have codimension two.
Their opposite-scalar error is paid by the physical grid estimate. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

theorem goodPrimeBox_of_small (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle) (f : ℕ) (four : 4≤f) (six : f≤6)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → singularCodim G 3 → geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite ∧ (∀ y≠0,affineDim (M.fiber y)≤1)) →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨b,p,C₁,C,positive,_,endpoint⟩ := effectiveEndpointRows_of_small base ι orth fourier support diagonal f four six
  let s := f+4
  let T := finiteSupportTable (originalRow f)
  let Q := quotientFrequencyTable (n-s) (oppositeRankTable s singleLineOppositeCost)
  let R := quotientFrequencyTable (n-s) T
  obtain ⟨v,_,oppBudget,opp⟩ := quotientOppositeRows gauss n f (by omega) room
  obtain ⟨e,lift⟩ := scalarPiece_nonzeroQuotientRows s n b
  have budget (a) (ha : a∈T) : 6*a.1-a.2≤5*((f+4:ℕ):ℝ)-16 := by
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp ha
    simpa only [Nat.cast_add,Nat.cast_ofNat] using originalRow_fifth_of_four f four six i
  have costs a (mem : a∈R++Q) : (1+(1:ℝ)/5)*a.1-(1/5)*a.2≤(n:ℝ)-3-1/5 := by
    rcases List.mem_append.mp mem with h|h
    · exact quotientFrequency_fifthExponent room T budget a h
    · linarith [oppBudget a h]
  obtain ⟨c,pos,M,mo,B₀,box⟩ := scaledMaskedTable_goodPrimeBox_of_vertex
    budgetArith difference K n (n+b) (e+v) (by omega) (C+2) (R++Q) (1/5) (by norm_num) (by norm_num) costs
  refine ⟨c,pos,M,mo,max 3 p,B₀,?_⟩
  intro B high P J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ J)
  let _ := fieldSize
  intro F hom nz chr G geo codim model vertices
  let k := 𝓞 K ⧸ J
  have char : 3<ringChar k := (le_max_left ..).trans_lt chr
  let φ := algebraMap k (Alg k)
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨rank,g,L,onto,eq,geog,shape⟩ := normalForms_residueQuotient _
    (fun M _ h pres deg ↦ M.genericallyFinite_effective pres h.2.1 deg) char geo model
  have codg := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp codim
  obtain ⟨E,_,_,cx,cod,_,_,_,est⟩ := endpoint k g ((le_max_right ..).trans_lt chr) geog.1 codg shape
  let Z := E.openSetᶜ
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
    apply lift k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) C T positive.le
    obtain ⟨S₀,size,estimates⟩ := (est ψ nt).2
    refine ⟨S₀,size,?_⟩
    intro y
    obtain ⟨a,ha,inside,bound⟩ := estimates y
    refine ⟨a,ha,inside,?_⟩
    by_cases zero : front (n:=s) y=0
    · simp only [zero,ite_true,norm_zero]
      exact mul_nonneg positive.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have on : S={x | geomGrid E.openSet x} := by ext x;change (¬extendVec φ x∈E.openSetᶜ) ↔ extendVec φ x∈E.openSet;simp
    simpa only [on,ite_eq_right zero] using bound
  have second : rows D Q v 2 := opp k ψ char nt g G L onto eq geog.1 shape
  refine ⟨fun z ↦ A z+D z,rows_add positive.le (by norm_num) first second,?_⟩
  intro h away l
  have kh : L h≠0 := by
    rw [surjectiveQuotient_vertex_of_effective L onto g eq rank] at away
    exact away
  simp only [A,D,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),kh,ite_false]
  exact le_rfl

/-- With five or six outputs the original box requires only the line-plus-points geometry and generic finiteness at the selected prime. -/
theorem goodPrimeBox (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle) (f : ℕ) (five : 5≤f) (six : f≤6)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (room : f+4≤n) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ (p : ℕ) (B₀ : ℝ),∀ B≥B₀,∀ P J : Ideal (𝓞 K),
      P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),P≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
      geoForm 3 G → singularCodim G 3 → geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ M.genericallyFinite) →
      (6≤f ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n P (M*B), (Ideal.Quotient.mk J) ∘ h ∈ vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,pos,R,ro,p,B₀,est⟩ := goodPrimeBox_of_small budgetArith difference gauss base ι orth fourier support diagonal
    f (by omega) six K n room
  refine ⟨c,pos,R,ro,max 2 p,B₀,?_⟩
  intro B late I J first big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let k := 𝓞 K ⧸ J
  rintro F hom nz high G geo cod ⟨M,model,shape,gen⟩
  change max 2 p < ringChar k at high
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  exact est B late I J first big apart F hom nz ((le_max_right 2 p).trans_lt high) geo cod
    ⟨M,model,shape,gen,smallFibres M five shape⟩

end DimensionGrowth.LinePoint
