/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineFlagCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! Local Frobenius traces on the coordinate principal opens of an affine
flag, evaluated over every finite extension of the section field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial MonoidalCategory
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] [Algebra k A] {E : Type} [Field E] [Fintype E] [Algebra k E]

def sectionStalkTrace (f : A →ₐ[k] E) (F : EtaleLinearHom.ModSheaf (Spec (.of A)) Coeff) : ℂ :=
  let Φ := AffineEtaleStalk.geometricPoint (Ω:=AlgebraicClosure E) f.toRingHom
  let g := AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic E (AlgebraicClosure E))⁻¹
  ι (LinearMap.trace Coeff ((Φ.sheafFiber (A:=ModuleCat.{0} Coeff)).obj F) (g.sheafFiber.app F).hom)

theorem sectionStalkTrace_additive (r : A) (et : Algebra.Etale A (Cover k r)) (f : A →ₐ[k] E) :
    sectionStalkTrace ι f (characterSheaf r et (twoAdicLift ι ψ))=ψ (Algebra.trace k E (f r)) := by
  let Ω := AlgebraicClosure E
  let F := characterSheaf r et (twoAdicLift ι ψ)
  let Φ := AffineEtaleStalk.geometricPoint (Ω:=Ω) f.toRingHom
  let g := AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω)⁻¹
  let v := (algebraMap E Ω).comp f.toRingHom
  let x : Fibre k (v r) := ⟨_,(exists_root k Ω (v r)).choose_spec⟩
  let e := characterStalkEvaluation r et (twoAdicLift ι ψ) v (geometricBase_compatible f.toRingHom f.commutes) x
  let : Module.Free Coeff _ := Module.Free.of_equiv e.symm
  let : Module.Finite Coeff _ := Module.Finite.equiv e.symm
  have eq : g.sheafFiber.app F = (twoAdicLift ι ψ (Algebra.trace k E (f r))) • 𝟙 _ := by
    ext z
    exact characterSheaf_frobenius_smul (Ω:=Ω) r et _ f.toRingHom f.commutes z
  change ι (LinearMap.trace Coeff ((Φ.sheafFiber (A:=ModuleCat.{0} Coeff)).obj F) (g.sheafFiber.app F).hom)=_
  rw [eq,ModuleCat.hom_smul,ModuleCat.hom_id,map_smul,LinearMap.trace_id,e.finrank_eq,Module.finrank_self]
  simp [twoAdicLift_apply]

theorem sectionStalkTrace_signed (r u : A) (unit : IsUnit u) (et : Algebra.Etale A (Cover k r))
    (ku : Algebra.Etale A (KummerSign.Cover u)) (f : A →ₐ[k] E) (odd : ringChar E≠2) :
    sectionStalkTrace ι f (characterSheaf r et (twoAdicLift ι ψ) ⊗ KummerSign.signSheaf u ku Coeff) =
      ψ (Algebra.trace k E (f r))*(quadraticChar E (f u):ℂ) := by
  dsimp only [sectionStalkTrace]
  exact (congrArg ι (KummerSign.weightedStalk_frobeniusTrace (Ω:=AlgebraicClosure E) r u et ku (twoAdicLift ι ψ) f unit odd)).trans (by rw [map_mul,twoAdicLift_apply,map_intCast])

namespace AffineFlagPhase
variable {d c : ℕ} (P : AffineFlagPhase k d c)
local notation "B" => Poly k d

/-- Evaluate the original sheaf on its principal open. Points with zero
marked coordinate contribute zero by extension by zero. -/
def localTrace (odd : ringChar k≠2) (y : Vec E d) : ℂ := by
  classical
  match P.marked with
  | none =>
    exact sectionStalkTrace ι (aeval y)
      (characterSheaf P.restricted (finiteEtale_fibre k (B) P.restricted).1 (twoAdicLift ι ψ))
  | some j =>
    let h := (X j : B)
    let U := Localization.Away h
    let : IsDomain U := Localization.Away.isDomain (MvPolynomial.X_ne_zero j)
    let v := algebraMap (B) U
    let unit : IsUnit (v h) := IsLocalization.Away.algebraMap_isUnit h
    let two : IsUnit (2:U) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k U)
    let F := characterSheaf (v P.restricted) (finiteEtale_fibre k U _).1 (twoAdicLift ι ψ) ⊗
      KummerSign.signSheaf (v h) (KummerSign.cover_finiteEtale _ unit two).1 Coeff
    exact if z : y j=0 then 0 else
      sectionStalkTrace ι (IsLocalization.Away.liftAlgHom (S:=U) (f:=aeval y) h (by simpa [h] using isUnit_iff_ne_zero.mpr z)) F

theorem localTrace_eq (odd : ringChar k≠2) (y : Vec E d) :
    P.localTrace ι ψ odd y = ψ (Algebra.trace k E (aeval y P.restricted)) *
      (match P.marked with | none => 1 | some j => (quadraticChar E (y j):ℂ)) := by
  classical
  unfold localTrace
  split
  · simp [sectionStalkTrace_additive]
  · rename_i j mark
    by_cases zero : y j=0
    · simp [zero]
    · have oddE : ringChar E≠2 := (Algebra.ringChar_eq k E) ▸ odd
      simp only [dite_eq_right zero]
      rw [sectionStalkTrace_signed ι ψ _ _ (IsLocalization.Away.algebraMap_isUnit (X j)) _ _ _ oddE]
      simp

def extensionStalkSum (odd : ringChar k≠2) (n : ℕ) : ℂ :=
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) (n+1)
  letI := Fintype.ofFinite E
  ∑ y : Vec E d,P.localTrace ι ψ odd y

theorem extensionStalkSum_eq (odd : ringChar k≠2) (n : ℕ) :
    P.extensionStalkSum ι ψ odd n = P.extensionSum ψ n := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) (n+1)
  let := Fintype.ofFinite E
  rw [P.extensionSum_eq]
  change (∑ y : Vec E d,_) = affineFieldPhaseSum ψ P.restricted P.marked E
  exact Finset.sum_congr rfl (fun y _ ↦ P.localTrace_eq ι ψ odd y)

end AffineFlagPhase
end DimensionGrowth.BettiPhaseGraph
