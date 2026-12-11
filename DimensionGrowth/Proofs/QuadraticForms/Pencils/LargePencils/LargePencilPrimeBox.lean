/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleOpenBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilDiagonal
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOrdinaryAverage
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilResidueRows
import Mathlib.NumberTheory.LegendreSymbol.Complex
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Both ideals act on the original integral polynomial in the count for large regular binary pencils. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.RegularPencil

/-- The original-box estimate at a pair of fifth-scale primes. For width
seven the short-vertex induction can supply the second alternative. -/
theorem primeBox_of_nonopposite (K : Type) [Field K] [NumberField K] (m n : ℕ)
    (wide : 7≤m) (fits : m+2≤n) (localRows : effectiveNonoppositeRows m) :
    ∃ (p₀ : ℕ) (c : ℝ), 0<c ∧ ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p₀<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → pencilCase G m Pencil.regular →
        (8≤m ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n I B, (Ideal.Quotient.mk J) ∘ h∈vertex G → h=0)) →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,A,_,one,hw,cut⟩ := integralBasisCutoff basis
  obtain ⟨C,d,b,p,_,localEstimate⟩ := originalRows_of_nonopposite m n wide localRows
  obtain ⟨U,T₁,up,ordinary⟩ := ordinaryCutoff K m n d b (by omega) (by omega) C basis u w hw A one
  obtain ⟨V,vp,T₂,diagonal⟩ := primeDiagonal (K:=K) n m wide fits basis u w hw A one
  obtain ⟨c,cp,T₃,finish⟩ := fifthScaleOpenBox_of_diagonal K n (n+(2+m+1)) (by omega) A U V one up vp
  refine ⟨max 3 p,c,cp,max (max T₁ T₂) (max T₃ 1),?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F hom nz char G geo pencil vertices
  obtain ⟨⟨h₁,h₂⟩,h₃,bo⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  let k := 𝓞 K ⧸ J
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos (zero_lt_one.trans_le bo) _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow (zero_le_one.trans bo) finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [vol] at inner outer
  let red := Ideal.Quotient.mk J
  have reduced := localEstimate k ((le_max_right ..).trans_lt char) G geo pencil
  obtain ⟨H,O,adm,ft,f,val,supp,off⟩ := ordinary B h₁ t ht vol finite outer I J small big apart.symm
    F ψ nt ((le_max_left ..).trans_lt char) geo.1 pencil reduced
  have eff := pencil.choose_spec.1
  have moment := diagonal B h₂ t ht vol I J small big apart G {x | geomGrid O x} eff ψ nt ft f val
    (fun x hx ↦ ⟨fun i ↦ (supp x hx i).1,fun i ↦ (supp x hx i).2⟩)
  apply finish B h₃ I J small big apart F hom nz geo (vertices.imp_left (fun h ↦ (show 10≤m+2 by omega).trans_eq eff.symm))
    H O adm (cutoffProduct (m:=n) basis u t) f (cutoffProduct_unit basis (fun z ↦ (hw z).2) t)
    val _ supp moment off
  intro x box
  rw [val,show cutoffProduct basis u t x=1 from inner x box,one_mul]

end DimensionGrowth.RegularPencil
