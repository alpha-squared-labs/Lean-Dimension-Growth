/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.PositiveBinaryFlagChart
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate

/-! A norm-bounded certificate for a geometric positive-output flag.
The coefficients of the cubic and the original hyperplane are integral.
Frame, quadratic radical and polar witnesses are eliminated over ℤ. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem positiveFlagChart_elimination {R : Type} [CommRing R] {n s : ℕ}
    (F : Poly R n) (a : Vec R n) (c : FlagRankChart n s) :
    ∃ T : PrimeSpectrum.ConstructibleSetData R, ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k),
      (∃ v : Vec k (PositiveFlagLength n s), (∀ t, positiveFlagTests (MvPolynomial.map φ F) (φ ∘ a) c.1 v t=0) ∧
        positiveFlagOpen (MvPolynomial.map φ F) (φ ∘ a) c v≠0) ↔
      ∃ U ∈ T, (∀ i, φ (U.g i)=0) ∧ φ U.f≠0 := by
  let ι : R →+* Poly R (PositiveFlagLength n s) := C
  let eqs := positiveFlagTests (MvPolynomial.map ι F) (ι ∘ a) c.1 X
  let unit := positiveFlagOpen (MvPolynomial.map ι F) (ι ∘ a) c X
  let e := Fintype.equivFin (PositiveFlagTest n s)
  obtain ⟨T,test⟩ := chart_elimination_over_parameters unit (eqs ∘ e.symm)
  refine ⟨T,?_⟩
  intro k _ _ φ
  rw [←test k φ]
  apply exists_congr
  intro v
  let ev := eval₂Hom φ v
  have base : ev.comp ι=φ := RingHom.ext fun r ↦ eval₂_C ..
  have args : ev ∘ X=v := funext fun i ↦ eval₂_X ..
  have normal : ev ∘ ι ∘ a=φ ∘ a := funext fun i ↦ RingHom.congr_fun base (a i)
  have mapEq (i) : eval₂ φ v (eqs i)=positiveFlagTests (MvPolynomial.map φ F) (φ ∘ a) c.1 v i := by
    change ev (positiveFlagTests (MvPolynomial.map ι F) (ι ∘ a) c.1 X i)=_
    rw [positiveFlagTests_map,MvPolynomial.map_map,base,args,normal]
  have mapUnit : eval₂ φ v unit=positiveFlagOpen (MvPolynomial.map φ F) (φ ∘ a) c v := by
    change ev (positiveFlagOpen (MvPolynomial.map ι F) (ι ∘ a) c X)=_
    rw [positiveFlagOpen_map,MvPolynomial.map_map,base,args,normal]
  rw [mapUnit]
  exact and_congr_left' ⟨fun h i ↦ (mapEq _).trans (h (e.symm i)),fun h i ↦
    (mapEq i).symm.trans (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h (e i))⟩

/-- A fixed finite set of functions in the parameter ring preserves the
existence of a positive flag on this normal, without a splitting condition. -/
theorem positiveBinaryFlag_specializationTests {R : Type} [CommRing R] {n s : ℕ}
    (size : s+3=n) (F : Poly R n) (a : Vec R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)]
      [Field l] [IsAlgClosed l] [NeZero (2:l)] (φ : R →+* k) (ψ : R →+* l),
      (∀ f ∈ H, φ f=0 ↔ ψ f=0) → (MvPolynomial.map φ F).IsHomogeneous 3 → (MvPolynomial.map ψ F).IsHomogeneous 3 →
      (φ ∘ a)≠0 → positiveBinaryFlag (MvPolynomial.map φ F) (dotProductEquiv k (Fin n) (φ ∘ a)).ker →
      (ψ ∘ a)≠0 ∧ positiveBinaryFlag (MvPolynomial.map ψ F) (dotProductEquiv l (Fin n) (ψ ∘ a)).ker := by
  choose T test using positiveFlagChart_elimination F a (s:=s)
  let tests (U : PrimeSpectrum.BasicConstructibleSetData R) := insert U.f (Finset.univ.image U.g)
  let H := Finset.univ.biUnion (fun c ↦ (T c).biUnion tests)
  refine ⟨H,?_⟩
  intro k l _ _ _ _ _ _ φ ψ agree hom hom' nz positive
  obtain ⟨c,v,frame⟩ := (positiveBinaryFlag_iff_chart hom size _ nz).mp positive
  obtain ⟨U,mem,zero,unit⟩ := (test c k φ).mp ⟨v,frame⟩
  have onChart (r) (h : r∈tests U) := agree r
    (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨U,mem,h⟩⟩)
  obtain ⟨w,eqs,nonzero⟩ := (test c l ψ).mpr ⟨U,mem,fun i ↦
    (onChart _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).mp (zero i),
    fun van ↦ unit ((onChart _ (Finset.mem_insert_self ..)).mpr van)⟩
  have pivot : ψ (a c.1) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nonzero).1).2
  have nz' : (ψ ∘ a)≠0 := fun zero ↦ pivot (congrFun zero c.1)
  exact ⟨nz',(positiveBinaryFlag_iff_chart hom' size _ nz').mpr ⟨c,w,eqs,nonzero⟩⟩

/-- The same nonzero element of the ring of integers works for every
residue realization. Its norm bound involves only the chosen number
field, dimension and the common width of the input coefficients. -/
theorem positiveBinaryFlag_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (a : Vec (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d ∈ F.support, integralWidth (F.coeff d : K) T) → (∀ i, integralWidth (a i : K) T) →
      let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
      (g ∘ a)≠0 → positiveBinaryFlag (MvPolynomial.map g F) (dotProductEquiv (Alg K) (Fin n) (g ∘ a)).ker →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] [NeZero (2:Alg k)] (ρ : 𝓞 K →+* k), ρ z≠0 →
          let r := (algebraMap k (Alg k)).comp ρ
          (r ∘ a)≠0 ∧ positiveBinaryFlag (MvPolynomial.map r F) (dotProductEquiv (Alg k) (Fin n) (r ∘ a)).ker := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X ((e i).castAdd n) : Poly ℤ (p+n)))
  let b (i : Fin n) : Poly ℤ (p+n) := X (i.natAdd p)
  obtain ⟨S,tests⟩ := positiveBinaryFlag_specializationTests (s:=n-3) (by omega) P b
  obtain ⟨D,cert⟩ := tests_normProduct K S
  refine ⟨D,?_⟩
  intro F a T big hom hF ha g nz flag
  let t := Fin.append (fun j : Fin p ↦ F.coeff (e.symm j).val) a
  let θ := (aeval t : Poly ℤ (p+n) →ₐ[ℤ] 𝓞 K).toRingHom
  have poly : MvPolynomial.map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using (affineFromCoefficients_recover F hom.totalDegree_le)
  have normal : θ ∘ b=a := by ext i; simp [b,θ,t]
  have width (i : Fin (p+n)) : integralWidth (t i : K) T := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [t,Fin.append_left]
      by_cases h : (e.symm j).val ∈ F.support
      · exact hF _ h
      rw [notMem_support_iff.mp h]
      change integralWidth (0:K) T
      exact ⟨isIntegral_zero,fun v ↦ by simp [Module.finrank_pos.ne',(by linarith : 0 ≤ T)]⟩
    · simpa only [t,Fin.append_right] using ha j
  obtain ⟨z,nonzero,norm,preserve⟩ := cert T t big width
  refine ⟨z,nonzero,norm,?_⟩
  intro k _ _ ρ retained r
  have inject : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have agree (s) (hs : s∈S) : (g.comp θ) s=0 ↔ (r.comp θ) s=0 := by
    change g (θ s)=0 ↔ algebraMap k (Alg k) (ρ (θ s))=0
    rw [map_eq_zero_iff _ inject,map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact (preserve (RingHom.ker ρ) retained s hs).symm
  have fg : MvPolynomial.map (g.comp θ) P=MvPolynomial.map g F := by rw [←MvPolynomial.map_map,poly]
  have fr : MvPolynomial.map (r.comp θ) P=MvPolynomial.map r F := by rw [←MvPolynomial.map_map,poly]
  have ag : (g.comp θ) ∘ b=g ∘ a := congrArg (g ∘ ·) normal
  have ar : (r.comp θ) ∘ b=r ∘ a := congrArg (r ∘ ·) normal
  simpa only [ar,fr] using tests (Alg K) (Alg k) (g.comp θ) (r.comp θ) agree
    (fg.symm ▸ hom.map g) (fr.symm ▸ hom.map r) (ag.symm ▸ nz) (by rwa [fg,ag])

end DimensionGrowth
