import Pd.Basic
import Pd.Prog
import Pd.Semantics

namespace Pd

open rtc


def top {Act PropVar} : Form Act PropVar := @Form.imp _ _ (@Form.bot _ _) (@Form.bot _ _)

def and {Act PropVar} (φ ψ : Form Act PropVar) : Form Act PropVar :=
  @Form.imp _ _ (@Form.imp _ _ φ (@Form.imp _ _ ψ (@Form.bot _ _))) (@Form.bot _ _)

def or  {Act PropVar} (φ ψ : Form Act PropVar) : Form Act PropVar :=
  @Form.imp _ _ (@Form.imp _ _ φ (@Form.bot _ _)) ψ

def not {Act PropVar} (φ : Form Act PropVar) : Form Act PropVar :=
  @Form.imp _ _ φ (@Form.bot _ _)


def dia {Act PropVar} (π : Prog Act PropVar) (φ : Form Act PropVar) : Form Act PropVar :=
  not (@Form.box _ _ π (not φ))


theorem box_mono {π : Prog Act PropVar} {φ ψ : Form Act PropVar} :
  (∀ w, formDen (W:=W) ρ I φ w → formDen (W:=W) ρ I ψ w) →
  ∀ w, formDen (W:=W) ρ I (@Form.box _ _ π φ) w →
        formDen (W:=W) ρ I (@Form.box _ _ π ψ) w := by
  intro h w hw v hv
  exact h v (hw v hv)

theorem sound_K
  {Act : Type u} {PropVar : Type v}
  (π : Prog Act PropVar) (φ ψ : Form Act PropVar)
  : Valid (@Form.imp _ _ (@Form.box _ _ π (@Form.imp _ _ φ ψ))
                      (@Form.imp _ _ (@Form.box _ _ π φ) (@Form.box _ _ π ψ))) := by
  intro W ρ I w h1 h2 v hv
  have h1' := h1 v hv
  have h2' := h2 v hv
  exact h1' h2'

theorem sound_seq_to_nested
  {Act : Type u} {PropVar : Type v}
  (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ (Prog.seq π σ) φ)
          (@Form.box _ _ π (@Form.box _ _ σ φ))) := by
  intro W ρ I w h
  intro u hu
  intro v hv
  have hseq : progDen (W:=W) ρ I (Prog.seq π σ) w v :=
    ⟨u, And.intro hu hv⟩
  exact h v hseq

theorem sound_nested_to_seq
  {Act : Type u} {PropVar : Type v}
  (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ π (@Form.box _ _ σ φ))
          (@Form.box _ _ (Prog.seq π σ) φ)) := by
  intro W ρ I w h v hv
  cases hv with
  | intro u hu =>
    exact h u hu.left v hu.right

theorem sound_choice_elim_left
  {Act : Type u} {PropVar : Type v}
  (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ (Prog.choice π σ) φ)
          (@Form.box _ _ π φ)) := by
  intro W ρ I w h v hv
  exact h v (Or.inl hv)

theorem sound_choice_elim_right
  {Act : Type u} {PropVar : Type v}
  (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ (Prog.choice π σ) φ)
          (@Form.box _ _ σ φ)) := by
  intro W ρ I w h v hv
  exact h v (Or.inr hv)

theorem sound_choice_intro
  {Act : Type u} {PropVar : Type v}
  (π σ : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ π φ)
          (@Form.imp _ _
            (@Form.box _ _ σ φ)
            (@Form.box _ _ (Prog.choice π σ) φ))) := by
  intro W ρ I w hπ hσ v hchoice
  cases hchoice with
  | inl hvπ => exact hπ v hvπ
  | inr hvσ => exact hσ v hvσ

theorem sound_test_to_impl
  {Act : Type u} {PropVar : Type v}
  (ψ φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.box _ _ (Prog.test ψ) φ)
          (@Form.imp _ _ ψ φ)) := by
  intro W ρ I w h hψ
  have hw : progDen (W:=W) ρ I (Prog.test ψ) w w := ⟨rfl, hψ⟩
  exact h w hw

theorem sound_impl_to_test
  {Act : Type u} {PropVar : Type v}
  (ψ φ : Form Act PropVar) :
  Valid (@Form.imp _ _
          (@Form.imp _ _ ψ φ)
          (@Form.box _ _ (Prog.test ψ) φ)) := by
  intro W ρ I w h v hv
  cases hv with
  | intro heq hψ =>
    cases heq with
    | refl => exact h hψ

theorem sound_Nec_rule
  {Act : Type u} {PropVar : Type v}
  (π : Prog Act PropVar) (φ : Form Act PropVar) :
  Valid φ → Valid (@Form.box Act PropVar π φ) := by
  intro h W ρ I w v hv
  exact h ρ I v

end Pd
