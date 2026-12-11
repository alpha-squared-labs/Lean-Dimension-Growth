/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerFrequencyCover
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportFiniteDefinition
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRationalCoordinate
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata

/-! Transfer of the top-degree Fourier support on a quadratic Kummer
cover. Each top component of the cover projects densely into a top
component of the original fibre. The original frequency pairs with
exactly the same output differences on this dense image. -/

public noncomputable section
open scoped Classical
open MvPolynomial Module
namespace DimensionGrowth

namespace Twists
variable {k : Type} [Field k] {p n m b e : ℕ} (T : Twists k p n m)

/-- Closure of the image of a top component on the actual covered
domain, and comparison of its output directions. The finite-fibre
assertion on the cover is used only on points of that domain. -/
theorem kummerCover_topComponent (size : T.size b) (z : Vec (Alg k) p)
    (dim : affineDim (T.domain z)=e) (C : Set (Vec (Alg k) (n+1)))
    (top : topComponent (T.kummerCover.domain z) C e) :
    ∃ V, topComponent (T.domain z) V e ∧
      outputDirections (T.D z) V ≤ outputDirections (T.kummerCover.D z) C := by
  let K := Alg k
  let Y := T.kummerCover.domain z
  let U := Y∩C
  let π : Vec K (n+1) → Vec K n := Fin.init
  let Z := π '' U
  let I := vanishingIdeal K Z
  let V := zeroLocus K I
  have yd := (T.kummerCover_dimension size z).trans dim
  have dense : vanishingIdeal K U=vanishingIdeal K C := by
    have h := minimalComponent_intersection_ideal Y _ (topComponent_minimalPrime yd top)
    rwa [show zeroLocus K (vanishingIdeal K C)=C from top.1] at h
  have primeU : (vanishingIdeal K U).IsPrime := dense ▸ top.2.1
  have ud : affineDim U=e := by rw [affineDim,dense]; exact top.2.2.1
  have polys : (fun (x : Vec K (n+1)) (i : Fin n) ↦ eval x (X i.castSucc))=π := by
    funext x i
    exact eval_X .. 
  have im := polynomialImage_vanishingIdeal U (fun i : Fin n ↦ X i.castSucc)
  rw [polys] at im
  have prime : I.IsPrime := by
    change (vanishingIdeal K (π '' U)).IsPrime
    rw [im]
    exact primeU.comap _
  let _ : I.IsPrime := prime
  have idealV : vanishingIdeal K V=I := IsPrime.vanishingIdeal_zeroLocus I
  have incl : Z⊆T.domain z := by rintro _ ⟨y,hy,rfl⟩; exact hy.1.1
  obtain ⟨B,good⟩ := kummerCover_sizes b
  obtain ⟨a,cx⟩ := zeroLocus_complexity (vanishingIdeal K C)
  have cxU := (T.kummerCover.baseFibre_complexity (good k p n m T size).2 z).inter (top.1 ▸ cx)
  have lo := constructible_fibre_dimension U ⟨_,cxU⟩ (fun i : Fin n ↦ X i.castSucc) (e:=0) (fun x ↦
    dimAtMost_zero_of_finite ((T.kummerCover_fibre_finite z x).subset fun y h ↦ ⟨h.1.1,funext fun i ↦ by
      change y i.castSucc=x i
      simpa only [eval_X] using h.2 i⟩))
  rw [polys,ud,Nat.cast_zero,add_zero] at lo
  have dz : affineDim Z=e := ((affineDim_mono incl).trans_eq dim).antisymm lo
  refine ⟨V,⟨congrArg (zeroLocus K) idealV,idealV ▸ prime,?_,zeroLocus_anti_mono (vanishingIdeal_anti_mono incl)⟩,?_⟩
  · rw [affineDim,idealV]; exact dz
  have nonempty : Z.Nonempty := by
    by_contra! empty
    exact prime.ne_top (by dsimp only [I]; rw [empty,vanishingIdeal_empty])
  obtain ⟨x₀,hx₀⟩ := nonempty
  obtain ⟨y₀,hy₀,rfl⟩ := hx₀
  let W := outputDirections (T.kummerCover.D z) C
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,x',hx',rfl⟩
  change T.D z x - T.D z x' ∈ W
  rw [←coordinateAnnihilator_involutive W]
  apply (mem_coordinateAnnihilator ..).mpr
  intro w hw
  let P := T.phasePolynomial z w-T.phasePolynomial z 0
  have value (v : Vec K n) : eval v P=dot w (T.D z v) := by
    simp only [P,map_sub,T.phasePolynomial_eval,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    abel
  let g := P - MvPolynomial.C (dot w (T.D z (π y₀)))
  have equation : g ∈ I := by
    rintro _ ⟨y,hy,rfl⟩
    have sub : T.kummerCover.D z y - T.kummerCover.D z y₀∈W :=
      Submodule.subset_span ⟨y,hy.2,y₀,hy₀.2,rfl⟩
    have ort := (mem_coordinateAnnihilator W w).mp hw _ sub
    rw [T.kummerCover_outputs,T.kummerCover_outputs,dotProduct_sub] at ort
    change dot w (T.D z (π y))-dot w (T.D z (π y₀))=0 at ort
    simpa only [g,aeval_eq_eval,map_sub,eval_C,value] using ort
  have same (t : Vec K n) (ht : t∈V) : dot w (T.D z t) = dot w (T.D z (π y₀)) := by
    simpa only [g,aeval_eq_eval,map_sub,eval_C,value,sub_eq_zero] using ht g equation
  rw [dotProduct_comm,dotProduct_sub,sub_eq_zero]
  exact (same x hx).trans (same x' hx').symm

end Twists

/-- Inclusion of the nonzero top stalk of the sign summand in that
of its étale double cover. It is a comparison of ranks on one
realization, for the original pair of parameters. -/
def KummerTopStalkSummand (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k≠2 → ψ≠1 → (∃ b,T.size b) → ∀ z w (e : ℕ), affineDim (T.domain z)=e →
      H.rank T.family ψ (Fin.append z w) (2*e) ≠ 0 →
        H.rank T.kummerCover.family ψ (Fin.append z w) (2*e) ≠ 0

/-- Each parameter can use the ordinary phase on its original domain or
the ordinary phase on its double cover, with unchanged frequencies. -/
@[expose] def KummerTopSupportAlternatives (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → ψ ≠ 1 → (∃ b,T.size b) → T.finiteFibres → ∀ z (e : ℕ), 0 < e → affineDim (T.domain z) = e →
      (∀ C, topComponent (T.domain z) C e → e < finrank (Alg k) (outputDirections (T.D z) C)) →
      let support := fun (s : ℕ) (F : Twists k p s m) ↦ {w | H.rank F.family ψ (Fin.append z w) (2*e) ≠ 0}
      support n T ⊆ support n T.withoutKummer ∨ support n T ⊆ support (n+1) T.kummerCover

theorem quadraticTwistSupport_of_topAlternatives (H : EtaleData) (plain : Claim.fourierSupport H)
    (fourier : Claim.perverseFourierInput H) (alternatives : KummerTopSupportAlternatives H) :
    Claim.quadraticTwistSupport H := by
  intro b
  obtain ⟨B,sizeCover⟩ := Twists.kummerCover_sizes b
  obtain ⟨d,p₁,base⟩ := plain B
  obtain ⟨D,ordinary⟩ := fourier_ordinarySupport H fourier b
  refine ⟨D,max 2 p₁,?_⟩
  intro k _ _ large p n m T ψ nontriv size _ finite e i supp
  have odd := ne_of_gt ((le_max_left 2 p₁).trans_lt large)
  have basic := ordinary k p n m T ψ odd nontriv size finite e i
  refine ⟨basic.1,fun z dim ↦ ⟨basic.2 z dim,?_⟩⟩
  rintro rfl a span
  by_cases small : a ≤ e
  · rcases basic.2 z dim with empty | ⟨le,rank⟩
    · exact Or.inl empty
    · exact Or.inr ⟨by omega,rank.trans (by exact_mod_cast (show m-(2*e-e)≤m-a by omega))⟩
  have wide (C) (hC : topComponent (T.domain z) C e) : e < finrank (Alg k) (outputDirections (T.D z) C) :=
    lt_of_lt_of_le (Nat.lt_of_not_ge small) (span C hC)
  have shrink {U : Set (Vec (Alg k) m)} (incl : supp z ⊆ U) (bound : codimAtLeast U a) : codimAtLeast (supp z) a := by
    rcases bound with empty | ⟨le,upper⟩
    · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ incl))
    · exact Or.inr ⟨le,(affineDim_mono incl).trans upper⟩
  rcases alternatives k p n m T ψ odd nontriv ⟨b,size⟩ finite z e (positive_dim_of_strict_outputSpan dim wide) dim wide with incl | incl
  · apply shrink incl
    exact ((base k ((le_max_right 2 p₁).trans_lt large) p n m T.withoutKummer ψ nontriv
      (sizeCover k p n m T size).1 (fun _ ↦ rfl) finite e (2*e)).2 z dim).2 rfl a span
  · apply shrink incl
    exact ((base k ((le_max_right 2 p₁).trans_lt large) p (n+1) m T.kummerCover ψ nontriv
    (sizeCover k p n m T size).2 (fun _ ↦ rfl) (T.kummerCover_finiteFibres finite) e (2*e)).2 z
      ((T.kummerCover_dimension size z).trans dim)).2 rfl a (by
        intro C top
        obtain ⟨V,vtop,le⟩ := T.kummerCover_topComponent size z dim C top
        exact (span V vtop).trans (Submodule.finrank_mono le))

/-- The original-frequency `Claim.quadraticTwistSupport` statement from `Claim.fourierSupport`,
ordinary Fourier support and the sign-summand inclusion at the single top degree. -/
theorem quadraticTwistSupport_of_kummerSummand (H : EtaleData) (plain : Claim.fourierSupport H)
    (fourier : Claim.perverseFourierInput H) (summand : KummerTopStalkSummand H) :
    Claim.quadraticTwistSupport H :=
  quadraticTwistSupport_of_topAlternatives H plain fourier fun k _ _ p n m T ψ odd nt size _ z e _ dim _ ↦
    Or.inr fun w hw ↦ summand k p n m T ψ odd nt size z w e dim hw

end DimensionGrowth
