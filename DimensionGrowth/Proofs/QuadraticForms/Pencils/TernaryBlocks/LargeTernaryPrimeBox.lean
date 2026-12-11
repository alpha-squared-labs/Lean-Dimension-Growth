/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalShiftLocus
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryPrimeDiagonal
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleOpenBox
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The fifth-scale estimate in the original number-field box at two
prescribed good primes of the count for a large ternary quadratic block. All geometric vertex displacements
are included in the diagonal. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The three finite-field estimates on the same original coordinate map. -/
@[expose] def LargeTernaryArithmeticRows (m n : ℕ) : Prop :=
    ∃ A b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n), geoForm 3 F → effective F=m+3 → ternaryBlock F m false →
      ∃ L : Vec k n →ₗ[k] Vec k (m+3), Function.Surjective L ∧ vertex F=L.ker ∧
        let y := fun z : Vec k n ↦ back (m:=m) (n:=3) (L z) 0
        let S := {x | y x≠0}
        ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ w, (¬(∀ v∈L.ker,dot w v=0) → singleFT ψ (centered F S) w=0) ∧
          ‖singleFT ψ (centered F S) w‖≤residueSize k^(((n-(m+3):ℕ):ℝ)+m/2+3)) ∧
        fitsFifth (fun z ↦ scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b ∧
        fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
          (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b

theorem largeTernary_primeBox (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (width : 7 ≤ m) (fits : m+3≤n)
    (rowsAt : LargeTernaryArithmeticRows m n := largeTernary_residueRows m n width)
    (budget : Claim.arithmeticDisplacementBudget := arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved) :
    ∃ (p₀ : ℕ) (c : ℝ), 0<c ∧ ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p₀<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → effective G=m+3 → ternaryBlock G m false →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨C,d,p,rows⟩ := rowsAt
  obtain ⟨s,hess⟩ := hessianRankLt_complexity n 3
  obtain ⟨a,ha,T₀,count⟩ := fifthScaleShiftGrid K n s
  let b := max (n+((m+3)+2)) d
  let M : ℝ := C+2
  have room : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) C]
  obtain ⟨U,T₁,up,average⟩ := fifthScale_ordinaryOpenCutoff budget
    K n b d (by omega) basis u w hw A a M one (zero_le_one.trans ha) room
  obtain ⟨V,vp,T₂,diagonal⟩ := largeTernary_primeDiagonal (K:=K) n m width fits basis u w hw A one
  obtain ⟨c,cp,T₃,finish⟩ := fifthScaleOpenBox_of_diagonal K n b (by omega) A U V one up vp
  refine ⟨max 3 p,c,cp,max (max T₀ T₁) (max T₂ (max T₃ 1)),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G geo eff shape
  obtain ⟨⟨d₀,d₁⟩,d₂,d₃,bo⟩ := (max_le_iff.trans
    (and_congr max_le_iff (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)))).mp high
  let k := 𝓞 K ⧸ J
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos (zero_lt_one.trans_le bo) _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow (zero_le_one.trans bo) finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  obtain ⟨L,sur,ker,est⟩ := rows k ((le_max_right ..).trans_lt char) G geo eff shape
  obtain ⟨H,O,adm,mask⟩ := largeTernary_admissibleMask L sur
  have adm' : admissibleOpen H O b := by
    obtain ⟨cx,planes,mark,len,dims,eq,stable⟩ := adm
    exact ⟨cx.enlarge (le_max_left ..),planes,mark,len.trans (le_max_left ..),dims,eq,stable⟩
  obtain ⟨single,first,second⟩ := est ψ nt
  rw [←mask] at single first
  obtain ⟨f,values,supp,_,off⟩ := average B d₁ t ht vol finite outer I J small big apart.symm ψ nt F geo.1 H O adm'
  have moment := diagonal B d₂ t ht vol I J small big apart G {x | geomGrid O x} eff ψ nt
    (fun w ↦ ⟨fun outside ↦ (single w).1 (by simpa only [ker,SetLike.mem_coe] using outside),
      by simpa only [add_assoc] using (single w).2⟩) f values
    (fun x hx ↦ ⟨fun i ↦ (supp x hx i).1,fun i ↦ (supp x hx i).2⟩)
  have inside x (box : ∀ i, integralWidth (x i:K) B) := inner x box
  have ten : 10 ≤ effective G := by omega
  apply finish B d₃ I J small big apart F hom nz geo (Or.inl ten)
    H O adm' (cutoffProduct (m:=n) basis u t) f (cutoffProduct_unit basis (fun z ↦ (hw z).2) t) values
    (fun x box ↦ by rw [values,show cutoffProduct basis u t x=1 from inside x box,one_mul]) supp moment
  intro D pool away
  let ι := algebraMap k (Alg k)
  let Z := {h | (hessian (geometric G) h).rank≤2}
  have cz : complexity Z s := by simpa only [Z,Nat.lt_succ_iff] using hess (Alg k) (geometric G) (geo.1.map ι)
  obtain ⟨allShifts,strata⟩ := count B d₀ I J small big apart.symm
  have few := strata Z 5 cz (largeTernary_originalLowHessian width ((le_max_left ..).trans_lt char) geo eff shape)
  let red := fun h : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ h
  have incl : ((D.filter (fun h ↦ (hessian (geometric G) (extendVec ι (red h))).rank ≤ 2) : Finset _) : Set _) ⊆
      {h∈shiftPool (K:=K) n I B | geomGrid Z (red h)} :=
    fun _ hh ↦ ⟨pool (Finset.mem_filter.mp hh).1,(Finset.mem_filter.mp hh).2⟩
  let Y := extendVec ι '' vertex G
  have vtx (h : Vec k n) : geomGrid Y h ↔ h∈vertex G := by
    constructor
    · rintro ⟨z,hz,eq⟩
      exact (show z=h from funext fun j ↦ ι.injective (congrFun eq j)) ▸ hz
    · exact fun hz ↦ ⟨h,hz,rfl⟩
  apply off Y D (fun h hh j ↦ ⟨(pool hh).1 j,(pool hh).2.1 j,
    fun v ↦ ((pool hh).2.2 j v).trans (le_mul_of_one_le_left (zero_le_one.trans bo) room)⟩)
    (fun h hh hit ↦ away h hh ((vtx _).mp hit))
    (by simpa only [Set.ncard_coe_finset] using (allShifts.subset pool).2)
    (by simpa only [Set.ncard_coe_finset,geomGrid,Z,red,G,Set.mem_ofPred_eq] using (few.subset incl).2) C 2 (by simp [M])
  · apply (first.enlarge (le_max_right ..)).of_norm_le
    intro z
    split_ifs
    · exact norm_zero.trans_le (norm_nonneg _)
    · exact le_rfl
  · simpa only [vtx] using second

end DimensionGrowth
