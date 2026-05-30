"""下推自动机(PDA)到上下文无关文法(CFG)的转换 - 带死变量剪枝优化"""

import sys
from pathlib import Path
from itertools import product


class PDA:
    """下推自动机"""

    def __init__(self):
        self.states = []
        self.input_alphabet = []
        self.stack_alphabet = []
        self.start_state = None
        self.start_stack = None
        self.accept_states = []
        self.transitions = []

    def __str__(self):
        lines = [
            f"状态集合: {self.states}",
            f"输入字母表: {self.input_alphabet}",
            f"栈字母表: {self.stack_alphabet}",
            f"初始状态: {self.start_state}",
            f"初始栈符号: {self.start_stack}",
            f"接受状态: {self.accept_states if self.accept_states else '(空栈接受)'}",
            "转移函数:"
        ]
        for t in self.transitions:
            state, inp, stack_top, next_state, stack_push = t
            lines.append(f"  δ({state},{inp},{stack_top}) = ({next_state},{stack_push})")
        return '\n'.join(lines)


class CFG:
    """上下文无关文法"""

    def __init__(self):
        self.productions = {}
        self.start = None
        self.nonterminals = set()
        self.terminals = set()

    def analyze(self):
        """根据产生式分析终结符和非终结符"""
        self.nonterminals = set(self.productions.keys())
        self.terminals = set()
        for rhs_list in self.productions.values():
            for rhs in rhs_list:
                for ch in rhs:
                    if ch.isupper() and ch in self.nonterminals:
                        continue
                    if ch != 'ε':
                        self.terminals.add(ch)

    def __str__(self):
        lines = []
        for nt in sorted(self.productions.keys()):
            rhs = self.productions[nt]
            lines.append(f"{nt}→{'|'.join(rhs)}")
        return '\n'.join(lines)


def parse_stack_symbols(stack_push: str, stack_alphabet: list) -> list:
    """将栈符号字符串解析为符号列表"""
    result = []
    i = 0
    while i < len(stack_push):
        matched = False
        for symbol in sorted(stack_alphabet, key=len, reverse=True):
            if stack_push[i:i+len(symbol)] == symbol:
                result.append(symbol)
                i += len(symbol)
                matched = True
                break
        if not matched:
            result.append(stack_push[i])
            i += 1
    return result


def parse_pda(text: str) -> PDA:
    """从文本解析PDA定义"""
    pda = PDA()
    lines = [l.strip() for l in text.strip().splitlines() if l.strip() and not l.strip().startswith('#')]

    section = None
    for line in lines:
        if line.lower().startswith('transitions:'):
            section = 'transitions'
            continue
        elif line.lower().startswith('states:'):
            pda.states = [s.strip() for s in line.split(':', 1)[1].split(',')]
            continue
        elif line.lower().startswith('input_alphabet:'):
            pda.input_alphabet = [s.strip() for s in line.split(':', 1)[1].split(',')]
            continue
        elif line.lower().startswith('stack_alphabet:'):
            pda.stack_alphabet = [s.strip() for s in line.split(':', 1)[1].split(',')]
            continue
        elif line.lower().startswith('start_state:'):
            pda.start_state = line.split(':', 1)[1].strip()
            continue
        elif line.lower().startswith('start_stack:'):
            pda.start_stack = line.split(':', 1)[1].strip()
            continue
        elif line.lower().startswith('accept_states:'):
            val = line.split(':', 1)[1].strip()
            val = val.split('#')[0].strip()
            pda.accept_states = [s.strip() for s in val.split(',')] if val else []
            continue

        if section == 'transitions':
            if '->' not in line:
                continue
            left, right = line.split('->', 1)
            left = left.strip()
            right = right.strip()

            parts = [s.strip() for s in left.split(',')]
            if len(parts) != 3:
                continue
            state, inp, stack_top = parts

            parts = [s.strip() for s in right.split(',')]
            if len(parts) != 2:
                continue
            next_state, stack_push = parts

            if stack_push != 'ε':
                stack_push = parse_stack_symbols(stack_push, pda.stack_alphabet)

            pda.transitions.append((state, inp, stack_top, next_state, stack_push))

    return pda


def make_triple(q, X, p):
    """创建三元组"""
    return (q, X, p)


def compute_alive_triples(pda):
    """
    计算存活的三元组（死变量剪枝）
    从所有出栈转移开始逆向搜索，标记所有可达的有效三元组
    """
    alive = set()
    for (q, a, X, r, Y) in pda.transitions:
        if Y == 'ε':
            alive.add((q, X, r))

    changed = True
    while changed:
        changed = False
        for (q, a, X, r, Y) in pda.transitions:
            if Y == 'ε':
                continue

            Y_list = Y if isinstance(Y, list) else [Y]
            k = len(Y_list)

            if k == 1:
                for p in pda.states:
                    if (r, Y_list[0], p) in alive and (q, X, p) not in alive:
                        alive.add((q, X, p))
                        changed = True
            else:
                for p in pda.states:
                    if (q, X, p) in alive:
                        continue
                    for middle in product(pda.states, repeat=k-1):
                        if (r, Y_list[0], middle[0]) not in alive:
                            continue
                        valid = True
                        for i in range(1, k-1):
                            if (middle[i-1], Y_list[i], middle[i]) not in alive:
                                valid = False
                                break
                        if not valid:
                            continue
                        if (middle[-1], Y_list[-1], p) in alive:
                            alive.add((q, X, p))
                            changed = True
                            break

    return alive


def pda_to_cfg(pda: PDA) -> tuple:
    """
    将PDA转换为等价的CFG
    返回: (三元组形式CFG, 简化形式CFG, triple_to_name映射)
    """
    cfg_triple = CFG()  # 三元组形式
    cfg_simple = CFG()  # 简化形式
    cfg_triple.start = "S"
    cfg_simple.start = "S"

    # 计算存活的三元组
    alive = compute_alive_triples(pda)

    # 为每个存活的三元组分配简化的名称
    triple_to_name = {}
    name_to_triple = {}
    counter = 0
    for triple in sorted(alive):
        name = f"s{counter}"
        triple_to_name[triple] = name
        name_to_triple[name] = triple
        counter += 1

    print(f"  存活三元组数量: {len(alive)}")
    print(f"  符号映射:")
    for name in sorted(triple_to_name.values(), key=lambda x: int(x[1:])):
        triple = name_to_triple[name]
        print(f"    {name} = [{triple[0]},{triple[1]},{triple[2]}]")

    # 为每个转移生成产生式
    for (q, a, X, r, Y) in pda.transitions:
        if Y == 'ε':
            triple = (q, X, r)
            if triple in triple_to_name:
                # 三元组形式
                nt_triple = f"[{q},{X},{r}]"
                cfg_triple.productions.setdefault(nt_triple, [])
                if a not in cfg_triple.productions[nt_triple]:
                    cfg_triple.productions[nt_triple].append(a)
                # 简化形式
                nt_simple = triple_to_name[triple]
                cfg_simple.productions.setdefault(nt_simple, [])
                if a not in cfg_simple.productions[nt_simple]:
                    cfg_simple.productions[nt_simple].append(a)
        else:
            Y_list = Y if isinstance(Y, list) else [Y]
            k = len(Y_list)

            if k == 1:
                for p in pda.states:
                    triple_qXp = (q, X, p)
                    triple_rYp = (r, Y_list[0], p)
                    if triple_qXp in triple_to_name and triple_rYp in triple_to_name:
                        # 三元组形式
                        nt_triple = f"[{q},{X},{p}]"
                        rhs_triple = f"{a}[{r},{Y_list[0]},{p}]"
                        cfg_triple.productions.setdefault(nt_triple, [])
                        if rhs_triple not in cfg_triple.productions[nt_triple]:
                            cfg_triple.productions[nt_triple].append(rhs_triple)
                        # 简化形式
                        nt_simple = triple_to_name[triple_qXp]
                        rhs_simple = f"{a}{triple_to_name[triple_rYp]}"
                        cfg_simple.productions.setdefault(nt_simple, [])
                        if rhs_simple not in cfg_simple.productions[nt_simple]:
                            cfg_simple.productions[nt_simple].append(rhs_simple)
            else:
                for p in pda.states:
                    triple_qXp = (q, X, p)
                    if triple_qXp not in triple_to_name:
                        continue
                    for middle in product(pda.states, repeat=k-1):
                        triples_alive = True
                        triple_list = [(r, Y_list[0], middle[0])]
                        for i in range(1, k-1):
                            triple_list.append((middle[i-1], Y_list[i], middle[i]))
                        triple_list.append((middle[-1], Y_list[-1], p))

                        for t in triple_list:
                            if t not in triple_to_name:
                                triples_alive = False
                                break

                        if triples_alive:
                            # 三元组形式
                            nt_triple = f"[{q},{X},{p}]"
                            rhs_triple = a + ''.join(f"[{t[0]},{t[1]},{t[2]}]" for t in triple_list)
                            cfg_triple.productions.setdefault(nt_triple, [])
                            if rhs_triple not in cfg_triple.productions[nt_triple]:
                                cfg_triple.productions[nt_triple].append(rhs_triple)
                            # 简化形式
                            nt_simple = triple_to_name[triple_qXp]
                            rhs_simple = a + ''.join(triple_to_name[t] for t in triple_list)
                            cfg_simple.productions.setdefault(nt_simple, [])
                            if rhs_simple not in cfg_simple.productions[nt_simple]:
                                cfg_simple.productions[nt_simple].append(rhs_simple)

    # 添加起始产生式
    cfg_triple.productions[cfg_triple.start] = []
    cfg_simple.productions[cfg_simple.start] = []
    for p in pda.states:
        triple = (pda.start_state, pda.start_stack, p)
        if triple in triple_to_name:
            # 三元组形式
            nt_triple = f"[{pda.start_state},{pda.start_stack},{p}]"
            if nt_triple not in cfg_triple.productions[cfg_triple.start]:
                cfg_triple.productions[cfg_triple.start].append(nt_triple)
            # 简化形式
            nt_simple = triple_to_name[triple]
            if nt_simple not in cfg_simple.productions[cfg_simple.start]:
                cfg_simple.productions[cfg_simple.start].append(nt_simple)

    cfg_triple.analyze()
    cfg_simple.analyze()
    return cfg_triple, cfg_simple, triple_to_name


def main():
    input_file = Path(__file__).parent / "input.txt"
    if len(sys.argv) > 1:
        input_file = Path(sys.argv[1])

    if not input_file.exists():
        print(f"错误：输入文件不存在: {input_file}")
        sys.exit(1)

    try:
        text = input_file.read_text(encoding='utf-8')
        pda = parse_pda(text)
    except Exception as e:
        print(f"解析错误: {e}")
        sys.exit(1)

    print("=" * 60)
    print("输入的下推自动机(PDA):")
    print("=" * 60)
    print(pda)

    print("\n" + "=" * 60)
    print("转换后的上下文无关文法(CFG):")
    print("=" * 60)
    cfg_triple, cfg_simple, triple_to_name = pda_to_cfg(pda)

    print("\n" + "-" * 60)
    print("【三元组形式】")
    print("-" * 60)
    print(cfg_triple)

    print("\n" + "-" * 60)
    print("【简化形式】")
    print("-" * 60)
    print(cfg_simple)


if __name__ == '__main__':
    main()
