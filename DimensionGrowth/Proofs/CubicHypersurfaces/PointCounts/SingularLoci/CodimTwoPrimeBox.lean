/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoMaskedAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCorrelationDiagonal
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockIntegralSieve
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The original two-prime box with a bounded codimension-two set
deleted from the endpoints. The same finite shift set controls the
diagonal of the retained weight and the signed small-prime count. -/

public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- At scale θ one can pay for reduced vertex displacements by the
effective rank, or by the full ambient dimension when the physical
shift pool contains only the zero displacement reducing to the vertex. -/
theorem scaledMaskedTable_goodPrimeBox_of_vertex (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n z b : ℕ) (hn : 2 ≤ n) (C : ℝ) (table : List (ℝ × ℕ)) (θ : ℝ) (tpos : 0<θ) (tsmall : θ<1)
    (exps : ∀ a∈table,(1+θ)*a.1-θ*a.2≤(n:ℝ)-3-θ) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      ∀ s : ℕ, 2≤θ*(s:ℝ) →
      (s=effective G ∨ (s=n ∧ ∀ h∈shiftPool (K:=K) n P (M*B),
        (Ideal.Quotient.mk Q) ∘ h ∈ vertex G → h=0)) →
      ∀ Z : Set (Vec (Alg (𝓞 K ⧸ Q)) n), complexity Z z → codimAtLeast Z 2 →
      let S := {y | ¬geomGrid Z y}
      (∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∃ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table b C ∧
          ∀ h∉vertex G,∀ l, ‖scalarPiece ψ G S (fun _ _ a r ↦ a*r*(a+r)≠0) h l +
            scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) h l‖ ≤ ‖V (Fin.append h l)‖) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,ao,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,do',diff⟩ := difference.2.1 K n basis A ao
  let M := max C (max A d)
  have am : A≤M := (le_max_left ..).trans (le_max_right ..)
  have dm : d≤M := (le_max_right ..).trans (le_max_right ..)
  have mo := ao.trans am
  obtain ⟨a,ap,nonvertex⟩ := codimTwo_maskedCorrelationAverage budget K n z b hn table basis u w hw M mo
  obtain ⟨v,vo,vertexEstimate⟩ := difference.2.2 K n M mo
  obtain ⟨k,kp,unrestricted⟩ := unrestrictedBoxShiftMoment difference.1 K n M mo
  obtain ⟨e,ep,diagonal⟩ := unitCutoff_diagonalFirstMomentAt K n M mo (1+θ) (by linarith)
  obtain ⟨T,Tpos,absorb⟩ := tableScale_absorb n θ tsmall.le a v k e ap (zero_le_one.trans vo) kp.le ep
  obtain ⟨c,cp,recover⟩ := smoothBlock_zeroBox_from_centeredExcept K n A ao
  obtain ⟨g,gp,grid⟩ := residueConstructible_box K n z 1 le_rfl
  obtain ⟨B₁,growth⟩ := eventually_atTop.mp ((tendsto_rpow_atTop tpos).eventually_gt_atTop ((2:ℝ)^finrank ℚ K*M))
  refine ⟨Real.sqrt (d*T)+c+g,add_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) cp) gp,
    M,mo,max (max 2 (2^finrank ℚ K*M+1)) B₁,?_⟩
  intro B high P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  intro F hom nz G s rank vertexBound Z mask cod S localRows
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,room⟩ := max_le_iff.mp early
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have spacious : 2^finrank ℚ K*M<B := by linarith
  obtain ⟨cop,loP,hiP,_,_,apart⟩ := twoPrime_dyadic_scales bp small big distinct spacious
  let L := B^θ
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have lo : 1≤L := Real.one_le_rpow one tpos.le
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  obtain ⟨finite,major,outer⟩ := cut n t ht
  rw [vol] at major outer
  let ρ := Ideal.Quotient.mk Q
  let red (x : Vec (𝓞 K) n) := ρ ∘ x
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (𝓞 K ⧸ Q)
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (𝓞 K ⧸ Q) (a:=1) one_ne_zero)
  have cutoffOuter (x : Vec (𝓞 K) n) (hx : cutoffProduct basis u t x≠0) :
      (fun i ↦ (x i:K)) ∈ integralBox K n (A*B) :=
    ⟨fun i ↦ (outer x hx i).1,fun i ↦ (outer x hx i).2⟩
  obtain ⟨f,val,support,_,identity⟩ := finiteCutoff_openCentered basis u w hw t ht (A*B) finite cutoffOuter Q F S
  let W (x : Vec (𝓞 K) n) := if red x ∈ S then cutoffProduct basis u t x else 0
  have unit (x) : 0≤W x ∧ W x≤1 := by
    dsimp only [W]
    split
    · exact cutoffProduct_unit basis (fun z ↦ (hw z).2) t x
    · norm_num
  have rep (x) : f x=W x*integralCentered F Q x := by
    rw [val x]; by_cases mem : red x∈S <;> simp [W,red,ρ] at mem ⊢
  have supp (x) (hx : x∈f.support) (i) : integralWidth (x i:K) (A*B) :=
    ⟨(support x hx).1 i,(support x hx).2 i⟩
  have suppM (x) (hx : x∈f.support) : x∈physicalShiftBox K n (M*B) :=
    ⟨fun i ↦ (support x hx).1 i,fun i v ↦ ((support x hx).2 i v).trans (mul_le_mul_of_nonneg_right am bp.le)⟩
  have diameter : 2^finrank ℚ K*(M*B)<(Q.absNorm:ℝ) := calc
    _ = (2^finrank ℚ K*M)*B := (mul_assoc ..).symm
    _ < B^θ*B := mul_lt_mul_of_pos_right (growth B late) bp
    _ = B^(1+θ) := by rw [←Real.rpow_add_one bp.ne',add_comm]
    _ ≤ _ := big.2.2.1
  have outerM (x : Vec (𝓞 K) n) (hx : cutoffProduct basis u t x≠0) (i) :
      integralWidth (x i:K) (M*B) :=
    ⟨(outer x hx i).1,fun v ↦ ((outer x hx i).2 v).trans (mul_le_mul_of_nonneg_right am bp.le)⟩
  have diag := diagonal B one Q big F W f unit rep suppM
  obtain ⟨H,h0,sizeH,diam,signedBound⟩ := diff P small.1 B L one lo hiP
  let D := H.biUnion fun h ↦ H.image (fun z ↦ h-z)
  have widths (h) (hh : h∈D) (i) : h i∈P ∧ integralWidth (h i:K) (M*B) :=
    ⟨(diam h hh i).1,(diam h hh i).2.1,fun v ↦ ((diam h hh i).2.2 v).trans (mul_le_mul_of_nonneg_right dm bp.le)⟩
  let cutV (h : Vec (𝓞 K) n) := red h∈vertex G
  let V := D.filter cutV
  let U := D.filter (fun h ↦ ¬cutV h)
  have boundV : (∑ h∈V,|finiteShiftPair f f h|)/L^n ≤ v*(∑ x∈f.support,(f x)^2)/L^s := by
    rcases vertexBound with rfl|⟨ambient,onlyZero⟩
    · exact (vertexEstimate P Q small.1 cop B L one lo loP apart D G f widths).2
    subst s
    have subset : V ⊆ {0} := by
      intro h hh
      obtain ⟨inside,inVertex⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_singleton.mpr (onlyZero h
        ⟨fun i ↦ (widths h inside i).1,fun i ↦ (widths h inside i).2.1,fun i ↦ (widths h inside i).2.2⟩ inVertex)
    apply div_le_div_of_nonneg_right _ (pow_nonneg lp.le _)
    calc
      _ ≤ ∑ h∈({0} : Finset (Vec (𝓞 K) n)),|finiteShiftPair f f h| :=
        Finset.sum_le_sum_of_subset_of_nonneg subset fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ x∈f.support,(f x)^2 := by
        simpa only [Finset.sum_singleton,finiteShiftPair] using correlation_le_diagonal f 0
      _ ≤ _ := le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) vo
  have shifts (h) (hh : h∈H) : h∈physicalShiftBox K n (M*B) := by
    have hd : h∈D := Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_image.mpr ⟨0,h0,sub_zero _⟩⟩
    exact ⟨fun i ↦ (widths h hd i).2.1,fun i ↦ (widths h hd i).2.2⟩
  have first := unrestricted B L one lp H ⟨0,h0⟩ sizeH shifts f suppM
  obtain ⟨V₀,⟨sets,geom,cover⟩,atShift⟩ := localRows ψ nt
  have rowsM : rows V₀ table b M := by
    refine ⟨sets,geom,?_⟩
    intro x
    obtain ⟨r,mem,loc,size⟩ := cover x
    exact ⟨r,mem,loc,size.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have remaining := nonvertex θ tpos tsmall exps B t ht two spacious vol finite outerM P Q small big distinct diameter
    ψ nt G Z mask cod f U (fun h hh ↦ widths h (Finset.mem_filter.mp hh).1) (fun h _ ↦ identity h) _ rowsM
    (fun h hh ↦ atShift (red h) (Finset.mem_filter.mp hh).2)
  have split := Finset.sum_filter_add_sum_filter_not D cutV (fun h ↦ |finiteShiftPair f f h|)
  have joined : (∑ h∈D,|finiteShiftPair f f h|)/L^n ≤
      a*B^((n:ℝ)-3-θ)+v*(∑ x∈f.support,(f x)^2)/L^s := by
    rw [←split,add_div]
    exact (add_le_add boundV remaining).trans_eq (add_comm ..)
  have avg := (absorb B one s rank _ _ _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) diag first joined).2
  have degree := (hom.map (Ideal.Quotient.mk P)).totalDegree_le
  have E := smoothBlock_signedBound bp small.2.2.1 (zero_le_one.trans do') Tpos
    (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (signedBound F f nz degree supp) avg lp
  have dim : dimAtMost Z (n-2:ℕ) := by
    rcases cod with empty | ⟨_,le⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ le
  have diameterOne : 2^finrank ℚ K*((1:ℝ)*B)<(Q.absNorm:ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mo bp.le) (by positivity)) diameter
  have bad := grid B one Q diameterOne Z (n-2) (Nat.sub_le ..) mask dim
  simp only [one_mul] at bad
  let removed := {x : Vec (𝓞 K) n | geomGrid Z (red x)}
  have good (x) (width : ∀ i,integralWidth (x i:K) B) (kept : x∉removed) : W x=1 :=
    (ite_eq_left (show red x∈S from kept)).trans (major x width)
  apply (recover B one θ tpos.le P Q small big F nz degree removed _ bad W f unit rep good supp).weaken
  rw [show B^(n-2:ℕ)=B^((n:ℝ)-2) by rw [←Real.rpow_natCast,Nat.cast_sub hn,Nat.cast_ofNat],add_mul,add_mul]
  exact add_le_add (add_le_add E le_rfl) le_rfl

/-- At scale θ the two scalar tests are imposed on the retained
nonopposite part and the unmasked opposite part, off the true vertex.
The large ideal can be nonprincipal. -/
theorem scaledMaskedTable_goodPrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n z b : ℕ) (hn : 2 ≤ n) (C : ℝ) (table : List (ℝ × ℕ)) (θ : ℝ) (tpos : 0<θ) (tsmall : θ<1)
    (exps : ∀ a∈table,(1+θ)*a.1-θ*a.2≤(n:ℝ)-3-θ) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      2≤θ*(effective G:ℝ) →
      ∀ Z : Set (Vec (Alg (𝓞 K ⧸ Q)) n), complexity Z z → codimAtLeast Z 2 →
      let S := {y | ¬geomGrid Z y}
      (∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∃ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table b C ∧
          ∀ h∉vertex G,∀ l, ‖scalarPiece ψ G S (fun _ _ a r ↦ a*r*(a+r)≠0) h l +
            scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) h l‖ ≤ ‖V (Fin.append h l)‖) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,M,_,B₀,count⟩ := scaledMaskedTable_goodPrimeBox_of_vertex budget difference K n z b hn C table θ tpos tsmall exps
  refine ⟨c,cp,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro F hom nz G rank
  exact count B high P Q small big apart F hom nz (effective G) rank (Or.inl rfl)

end DimensionGrowth
