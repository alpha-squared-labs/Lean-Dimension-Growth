/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourZeroShiftRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeEndpoints
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! The full opposite-scalar Fourier table on the actual finite field for
the rank-one ruled quadric, including the original vertex and zero
frequency. The geometric low-rank displacement support controls all
translated hyperplane deletions. -/
@[expose] public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
open ExceptionalFour (allOppositeTable oppositeZeroShift)

theorem geometricRanks {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (sing : affineDim (singularCone F)=4) (model : presentation F) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨G,hg,L,sur,form⟩ := model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  apply displacementRanks F hom sing G hg e
  intro h
  rw [←normal_value G hg];exact form h

/-- The unmasked opposite-scalar table at theta=1/4, for the original
finite-field polynomial and character in its eight effective variables. -/
theorem unmaskedOppositeRows : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k 8) (ψ : AddChar k ℂ),3<ringChar k → F.IsHomogeneous 3 → singularCodim F 3 →
    presentation (geometric F) → ψ≠1 →
    rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,applyRows⟩ := eightVariable_oppositeRows
  refine ⟨b,?_⟩
  intro k _ _ F ψ char hom cod model nt
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  obtain ⟨d,hd,eq⟩ := cod
  obtain rfl : d=4 := by omega
  obtain ⟨low,mid⟩ := geometricRanks (geometric F) (hom.map _) (by simpa using hd) model
  obtain ⟨G,hg,mod⟩ := model
  have eff := fourNormal_effective (hom.map _) (normal G hg) mod (show affineDim (singularCone (geometric F))=(4:ℕ) from hd) rfl
  exact applyRows k F ψ hom ((effective_baseChange (E:=Alg k) F).symm.trans eff)
    nt (by omega) low mid

/-- Completing the eight-variable opposite table at the single pair (0,0)
uses the exact Fourier transform of the constant zero-displacement kernel. -/
theorem includeZero {k : Type} [Field k] [Fintype k] {b : ℕ} (F : Poly k 8)
    (ψ : AddChar k ℂ) (nt : ψ≠1)
    (nonzero : rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (oppositeRankTable 8 eightVariableOppositeCost) b 2) :
    rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      allOppositeTable (max 34 b) 2 := by
  obtain ⟨S,sets,cover⟩ := nonzero
  let extra : ℝ × ℕ := (7,16)
  let origin := ({0} : Set (Vec (Alg k) 16))
  let U (a : ℝ × ℕ) := if a=extra then origin else S a
  have disjoint {a : ℝ × ℕ} (old : a∈oppositeRankTable 8 eightVariableOppositeCost) : a≠extra := by
    rintro rfl
    rcases oppositeRankTable_mem old with no|⟨r,f,pos,cap,par,e⟩
    · norm_num [extra] at no
    · have exp := congrArg Prod.fst e
      have positive : (0:ℝ)<r := by exact_mod_cast pos
      cases f <;> norm_num [extra] at exp <;> linarith
  refine ⟨U,?_,?_⟩
  · intro a mem
    rcases List.mem_cons.mp mem with rfl|old
    · have originEq : origin = ((⊥ : Submodule (Alg k) (Vec (Alg k) 16)) : Set _) := by ext x; simp [origin]
      have accounted : complexity origin 34 := originEq ▸ quadricZeroCentre_linearSpace_complexity (⊥ : Submodule (Alg k) (Vec (Alg k) 16))
      have dim : codimAtLeast origin 16 := Or.inr ⟨le_rfl,affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
      simpa only [U,extra,ite_true] using And.intro (accounted.enlarge (le_max_left 34 b)) dim
    · simpa only [U,disjoint old,ite_false] using And.intro ((sets a old).1.enlarge (le_max_right 34 b)) (sets a old).2
  · intro z
    by_cases both : front (m:=8) (n:=8) z=0 ∧ back (m:=8) (n:=8) z=0
    · have zero : z=0 := by
        funext i
        cases i using Fin.addCases (m:=8) (n:=8) with
        | left i => exact congrFun both.1 i
        | right i => exact congrFun both.2 i
      have inside : extendVec (algebraMap k (Alg k)) z∈origin := by
        rw [zero];change extendVec _ 0=0;funext i;exact map_zero _
      refine ⟨extra,List.mem_cons_self,by simpa only [U,ite_true] using inside,?_⟩
      dsimp only
      rw [both.1,both.2,oppositeZeroShift F ψ nt,ite_eq_left rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
      let q := (Fintype.card k:ℝ)
      have qp : 0<q := by dsimp [q];positivity
      have one : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
      have small : q⁻¹^2≤q⁻¹ := by
        rw [pow_two]
        exact mul_le_of_le_one_right (inv_nonneg.mpr qp.le) (inv_le_one_of_one_le₀ one)
      change |q⁻¹-q⁻¹^2| *q^8≤2*q^(7:ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr small),show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast]
      calc _ ≤ q⁻¹*q^8 := mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
           _ = q^7 := by field_simp
           _ ≤ _ := by linarith [pow_nonneg qp.le 7]
    · obtain ⟨a,old,mem,cap⟩ := cover z
      refine ⟨a,List.mem_cons_of_mem _ old,by simpa only [U,disjoint old,ite_false] using mem,?_⟩
      by_cases head : front (m:=8) (n:=8) z=0
      · dsimp only
        have nz : back (m:=8) (n:=8) z≠0 := fun hz ↦ both ⟨head,hz⟩
        rw [head,oppositeZeroShift F ψ nt,ite_eq_right nz,mul_zero,norm_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · simpa only [head,ite_false] using cap

/-- The genuine unmasked opposite-scalar Fourier transform on every
original displacement, including zero and all vertex directions. -/
theorem allOriginalOppositeRows (n : ℕ) : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    presentation (geometric F) → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) allOppositeTable) b 2 := by
  obtain ⟨c,eight⟩ := unmaskedOppositeRows
  obtain ⟨b,lift⟩ := scalarPiece_quotientRows 8 n (max 34 c)
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  obtain ⟨_,G,L,onto,eq,geoG,modelG⟩ := residueQuotient char geo cod model
  have base := includeZero G ψ nt (eight k G ψ char geoG.1 ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) modelG nt)
  rw [eq]
  simpa only [Set.preimage_univ] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base

/-- Original displacement support for any number of vertex coordinates.
On either affine translate of any deleted hyperplane constant differences
force membership in this same bounded codimension-four locus. -/
theorem originalEndpointSupport (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → singularCodim F 3 → presentation (geometric F) →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4 ∧ ∀ (J : Submodule (Alg k) (Vec (Alg k) n)),
      finrank (Alg k) J+1=n → ∀ (u h : Vec (Alg k) n) (c : Alg k),
      (∀ x∈J,eval (u+x+h) (geometric F)-eval (u+x) (geometric F)=c) → h∈S := by
  obtain ⟨b,size⟩ := hessianRankLt_complexity n 3
  refine ⟨b,?_⟩
  intro k _ _ F char geo cod model S
  have high := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:Alg k)≠0 := fun zero ↦
    (hi.trans_lt high).not_ge (Nat.le_of_dvd lo ((ringChar.spec (Alg k) i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨_,G,L,onto,eq,geoG,shape⟩ := residueQuotient char geo cod model
  obtain ⟨d,hd,fit⟩ := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain rfl : d=4 := by omega
  have gh : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have fh : (geometric F).IsHomogeneous 3 := geo.1.map _
  have cap := (geometricRanks (geometric G) (geoG.1.map _) (by simpa using hd) shape).1
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have loci : S=P ⁻¹' {x | (hessian (geometric G) x).rank≤2} := by
    ext h
    change (hessian (geometric F) h).rank≤2 ↔ _
    rw [pull,cubicHessian_rank_surjectivePullback P sur gh]
    rfl
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using size (Alg k) (geometric F) fh,
    loci ▸ codimAtLeast_surjectivePreimage P sur cap,
    fun J rank u h c same ↦ MovingEightOpposite.affine_translation_rank (geo.1.map _) J rank u h c same⟩

end DimensionGrowth.SingleLineRankOneQuadric
