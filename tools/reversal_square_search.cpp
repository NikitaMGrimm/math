#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using u128 = unsigned __int128;

namespace {

u128 power10(unsigned exponent) {
    u128 value = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        value *= 10;
    }
    return value;
}

u128 reverse_fixed(u128 value, unsigned width) {
    u128 result = 0;
    for (unsigned i = 0; i < width; ++i) {
        result = 10 * result + value % 10;
        value /= 10;
    }
    return result;
}

u128 ceil_sqrt(u128 value, u128 upper_bound) {
    u128 low = 0;
    u128 high = upper_bound;
    while (high - low > 1) {
        const u128 middle = low + (high - low) / 2;
        if (middle * middle >= value) {
            high = middle;
        } else {
            low = middle;
        }
    }
    return high;
}

std::string decimal(u128 value) {
    if (value == 0) {
        return "0";
    }
    std::string result;
    while (value != 0) {
        result.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    }
    return std::string(result.rbegin(), result.rend());
}

struct LengthResult {
    u128 scanned_blocks = 0;
    u128 tested_candidates = 0;
    std::vector<u128> hits;
};

LengthResult scan_length(unsigned length) {
    const unsigned low_width = length / 2;
    const unsigned high_width = length - low_width;
    const u128 low_base = power10(low_width);
    const u128 high_base = power10(high_width);
    const u128 first_high = power10(high_width - 1);
    const u128 first_n = power10(length - 1);
    const u128 last_n = power10(length) - 1;

    // A length-L square has either 2L-1 or 2L digits.  This is the first
    // integer whose square has 2L digits.
    const u128 crossover = ceil_sqrt(power10(2 * length - 1), power10(length));
    const u128 low_suffix_power = power10(length - 1);
    const u128 high_suffix_power = power10(length);

    LengthResult result;
    for (u128 high = first_high; high < high_base; ++high) {
        const u128 block_low = high * low_base;
        const u128 block_high = (high + 1) * low_base - 1;
        const u128 reversed_high = reverse_fixed(high, high_width);

        // Split at the square-length crossover so that the denominator is
        // constant on each segment.
        for (unsigned segment = 0; segment < 2; ++segment) {
            u128 low = block_low;
            u128 upper = block_high;
            u128 suffix_power = low_suffix_power;
            if (segment == 0) {
                if (low >= crossover) {
                    continue;
                }
                if (upper >= crossover) {
                    upper = crossover - 1;
                }
            } else {
                if (upper < crossover) {
                    continue;
                }
                if (low < crossover) {
                    low = crossover;
                }
                suffix_power = high_suffix_power;
            }

            const u128 scale = high_base * suffix_power;
            u128 first_t = (low * low) / scale;
            u128 last_t = (upper * upper) / scale;
            if (first_t >= low_base) {
                first_t = low_base - 1;
            }
            if (last_t >= low_base) {
                last_t = low_base - 1;
            }

            for (u128 t = first_t; t <= last_t; ++t) {
                ++result.tested_candidates;
                const u128 low_block = reverse_fixed(t, low_width);
                const u128 n = high * low_base + low_block;
                if (n < low || n > upper || n < first_n || n > last_n || n % 10 == 0) {
                    continue;
                }

                const u128 reversal = t * high_base + reversed_high;
                if ((n * n) / suffix_power == reversal) {
                    result.hits.push_back(n);
                }
            }
        }
        ++result.scanned_blocks;
    }
    return result;
}

unsigned parse_unsigned(const char *text) {
    char *end = nullptr;
    const unsigned long value = std::strtoul(text, &end, 10);
    if (*text == '\0' || *end != '\0' || value > 18) {
        std::cerr << "length must be an integer in [1, 18]\n";
        std::exit(2);
    }
    return static_cast<unsigned>(value);
}

} // namespace

int main(int argc, char **argv) {
    unsigned min_length = 1;
    unsigned max_length = 14;
    for (int i = 1; i < argc; ++i) {
        const std::string option = argv[i];
        if (option == "--min-length" && i + 1 < argc) {
            min_length = parse_unsigned(argv[++i]);
        } else if (option == "--max-length" && i + 1 < argc) {
            max_length = parse_unsigned(argv[++i]);
        } else {
            std::cerr << "usage: reversal_square_search [--min-length L] [--max-length L]\n";
            return 2;
        }
    }
    if (min_length == 0 || max_length == 0 || min_length > max_length) {
        std::cerr << "require 1 <= min-length <= max-length\n";
        return 2;
    }

    for (unsigned length = min_length; length <= max_length; ++length) {
        const LengthResult result = scan_length(length);
        std::cout << "L=" << length
                  << " blocks=" << decimal(result.scanned_blocks)
                  << " candidates=" << decimal(result.tested_candidates)
                  << " hits=" << result.hits.size();
        for (const u128 hit : result.hits) {
            std::cout << ' ' << decimal(hit);
        }
        std::cout << '\n';
    }
}
