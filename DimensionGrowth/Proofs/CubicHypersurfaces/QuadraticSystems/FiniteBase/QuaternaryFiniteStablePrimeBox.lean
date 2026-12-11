/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteOppositeRows
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient

/-! A stable finite-base geometric presentation at the large prime
gives the sharp integral count in the original number-field box. -/

public noncomputable section
open Module MvPolynomial Matrix NumberField
open scoped Classical
namespace DimensionGrowth

/-- Both full scalar pieces, with the zero displacement reserved for the
diagonal, in the geometrically effective quotient over the residue field. -/
theorem quaternaryFinite_stableCorrelationRows (gauss : Claim.quadraticAndScalarSums)
    (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists) (f : ℕ) (lo : 4≤f) (hi : f≤10) :
    let n := f+4
    let table := quaternaryFiniteBaseTable f++oppositeRankTable n (fun r ↦ 7-r)
    ∃ (C : ℝ) (d p : ℕ),0<C ∧ (∀ a∈table,6*a.1-a.2≤5*(n:ℝ)-16) ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ∀ F : Poly k n,
        geoForm 3 F → geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite ∧ (8≤f ∨ ¬ramifiedResidualBase M)) →
        ∀ ψ : AddChar k ℂ,ψ≠1 → ringChar k≠2 →
          rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z))
            table d C := by
  intro n table
  obtain ⟨C,b,p,cp,ordinary⟩ := quaternaryFiniteBase_nonoppositeRows f lo endpoint top
  obtain ⟨d,opposite⟩ := quaternaryFinite_oppositeFixedRows gauss f lo
  refine ⟨C+2,b+d,p,by linarith,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (quaternaryFiniteBaseTable_fifth f lo hi a ha).trans_eq (by dsimp [n];push_cast;ring)
    exact quaternaryFinite_oppositeTable_fifth n (by dsimp [n];omega) a ha
  · rintro k _ _ _ _ high F geo ⟨M,model,base,gen,stable⟩ ψ nt odd
    obtain ⟨e,H,N,defn,finite,generic,form⟩ := quaternaryFinite_stableFrame F geo.1 M model base gen stable
    exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2)
      (ordinary k high F e H N finite generic defn form ψ nt)
      (opposite k F ψ geo.1 ⟨M,model,base,gen⟩ nt odd)

theorem quaternaryFinite_stablePrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (endpoint : Claim.endpointInjection) (top : Claim.topDegreeTwists)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 6≤f) (hi : f≤10) (fit : f+4≤n) :
    ∃ (p : ℕ) (c : ℝ),0<c ∧ ∃ T : ℝ,∀ B≥T, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))),I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 → p<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → geomNormal G 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite ∧ (8≤f ∨ ¬ramifiedResidualBase M)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let s := f+4
  let T := quaternaryFiniteBaseTable f++oppositeRankTable s (fun r ↦ 7-r)
  obtain ⟨C,d,p,cp,cost,estimate⟩ := quaternaryFinite_stableCorrelationRows gauss endpoint top f (by omega) hi
  let U := quotientFrequencyTable (n-s) T
  obtain ⟨b,lift⟩ := centeredCorrelation_quotientRows s n d
  obtain ⟨c,pos,B₀,box⟩ := scaledTable_goodPrimeBox budget difference K n b C U (1/5) (by norm_num) (by norm_num)
    (quotientFrequency_fifthExponent fit T cost)
  refine ⟨max 3 p,c,pos,B₀,?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let k := 𝓞 K ⧸ J
  let _ := Fintype.ofFinite k
  intro F hom nz high G geo geom
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0<3) ((ringChar.spec k 3).mp (by simpa using h))
    omega⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨rank,W,L,onto,eq,geoW,modelW⟩ :=
    normalForms_residueQuotient _ (fun M _ h pres deg ↦ M.genericallyFinite_effective pres h.2.1 deg) char geo geom
  have paid : 2≤(1/5:ℝ)*(effective G:ℝ) := by
    rw [rank,Nat.cast_add,Nat.cast_ofNat]
    linarith [(show (6:ℝ)≤f by exact_mod_cast lo)]
  apply box B large I J (by simpa only [show (1-(1:ℝ)/5)=4/5 by norm_num] using small)
    (by simpa only [show (1+(1:ℝ)/5)=6/5 by norm_num] using big) apart F hom nz paid
  intro _ ψ nt
  let V (z : Vec k (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)
  have row : rows V U b C := by
    change rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z)) U b C
    rw [eq]
    exact lift k L onto W ψ nt C T cp.le (estimate k ((le_max_right ..).trans_lt high) W geoW modelW ψ nt (by omega))
  refine ⟨V,row,?_⟩
  intro h outside l
  have away : L h≠0 := by
    intro zero
    apply outside
    change polar G h=0
    rw [eq,polar_linearPullback,zero,show polar W 0=0 by simp [polar],map_zero]
  change _≤‖if L (front (Fin.append h l))=0 then 0 else
    correlationFT ψ (centered G Set.univ) (front (Fin.append h l)) (back (Fin.append h l))‖
  rw [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),ite_eq_right away]

end DimensionGrowth
