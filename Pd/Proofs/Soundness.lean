import Pd.Basic
import Pd.Prog
import Pd.Form
import Pd.Semantics

namespace Pd
open rtc

theorem sound_imp1
  {Act : Type u} {PropVar : Type v}
  (φ ψ : Form Act PropVar) :
  Valid (@Form.imp Act PropVar φ (@Form.imp Act PropVar ψ φ)) := by
  intro W ρ I w hφ hψ; exact hφ

theorem sound_imp2
  {Act : Type u} {PropVar : Type v}
  (φ ψ χ : Form Act PropVar) :
  Valid
    (@Form.imp Act PropVar
      (@Form.imp Act PropVar φ (@Form.imp Act PropVar ψ χ))
      (@Form.imp Act PropVar
        (@Form.imp Act PropVar φ ψ)
        (@Form.imp Act PropVar φ χ))) := by
  intro W ρ I w h1 h2 hφ
  exact (h1 hφ) (h2 hφ)

theorem sound_MP_rule
  {Act : Type u} {PropVar : Type v}
  (φ ψ : Form Act PropVar) :
  Valid (@Form.imp Act PropVar φ ψ) →
  Valid φ →
  Valid ψ := by
  intro h1 h2 W ρ I w
  exact h1 ρ I w (h2 ρ I w)

theorem soundness_final
  {Act : Type u} {PropVar : Type v}
  {φ : Form Act PropVar} :
  Provable Act PropVar φ → Valid φ := by
  intro h
  induction h with
  | ax_imp1 φ ψ =>
      exact sound_imp1 φ ψ
  | ax_imp2 φ ψ χ =>
      exact sound_imp2 φ ψ χ
  | ax_K π φ ψ =>
      exact sound_K π φ ψ
  | ax_seq_to_nested π σ φ =>
      exact sound_seq_to_nested π σ φ
  | ax_nested_to_seq π σ φ =>
      exact sound_nested_to_seq π σ φ
  | ax_choice_el π σ φ =>
      exact sound_choice_elim_left π σ φ
  | ax_choice_er π σ φ =>
      exact sound_choice_elim_right π σ φ
  | ax_choice_intro π σ φ =>
      exact sound_choice_intro π σ φ
  | ax_test_to_impl ψ φ =>
      exact sound_test_to_impl ψ φ
  | ax_impl_to_test ψ φ =>
      exact sound_impl_to_test ψ φ
  | ax_star_ind π φ =>
      exact sound_star_induction π φ
  | MP h1 h2 ih1 ih2 =>
      exact sound_MP_rule _ _ ih1 ih2
  | Nec π hφ ih =>
      exact sound_Nec_rule π _ ih

end Pd
